-- SPDX-FileCopyrightText: © 2026 Jonathan D.A. Jewell (hyperpolymath) <j.d.a.jewell@open.ac.uk>
-- SPDX-License-Identifier: MPL-2.0
||| The reference validator: JValue -> Document, rejecting malformed Trope IR and
||| NAMING the offending coordinate. This is the validation boundary (HC-3): the
||| three deceptive grades (Falsified/Misbound/Conflated) and any untagged merge
||| are rejected here, and HC-4 (bond coherent with the bearer's fate) is enforced
||| so incoherent grades cannot decode.
module Checker.Decode

import Data.List
import Data.String
import Trope.Fidelity
import Trope.Coords
import Trope.Grade
import Checker.Json
import Checker.Ir

%default covering

kOf : JValue -> Maybe String
kOf v = field "k" v >>= asStr

||| Refuse a key the schema does not list for this object. Every object in the
||| schema is closed (`additionalProperties: false`). A key outside `allowed` is
||| a fault and never ignored: a misspelt demand (`mrege` for `merge`) that is
||| skipped is a demand that is not enforced. A value that is not an object
||| passes here and is left to the caller. Mirrors the Rust fast core
||| (lib.rs::closed), with the same message.
closed : String -> List String -> JValue -> Either String ()
closed path allowed (JObj kvs) =
  case find (\kv => not (elem (fst kv) allowed)) kvs of
    Just (k, _) => Left (path ++ ": unknown key \"" ++ k ++ "\"")
    Nothing     => Right ()
closed _ _ _ = Right ()

||| The keys the schema allows on each closed object (schemas/trope-ir.schema.json).
docKeys : List String
docKeys = ["$schema", "$comment", "version", "profile", "nodes", "edges", "use_model"]

nodeKeys : List String
nodeKeys = ["id", "type", "present", "codomain", "label"]

edgeKeys : List String
edgeKeys = ["id", "effect", "inputs", "output", "grade", "note"]

gradeKeys : List String
gradeKeys = ["fate", "bond", "merge"]

fateKeys : List String
fateKeys = ["quality", "bearer", "context", "record"]

useModelKeys : List String
useModelKeys = ["id", "label", "output", "floor"]

decodeDelta : String -> JValue -> Either String Delta
decodeDelta path (JNum n) = if n < 0 then Left (path ++ ": negative delta")
                                     else Right (Q (cast n))
decodeDelta path (JStr "inf") = Right Total
decodeDelta path (JStr "top") = Right Unknown
decodeDelta path _ = Left (path ++ ": delta must be a non-negative integer or \"inf\"/\"top\"")

||| R-2026-07-07-03 (A3, ADR 0004): the spec's `Attenuated(0) = Present`
||| identification is imposed by NORMALIZATION AT IR INGEST — `Atten (Q 0)` is
||| rewritten to `Present` here, before any grading. Composition preserves
||| normal forms (finite tropical addition reaches 0 only from 0 + 0), so the
||| verified core's algebra is untouched.
normFate : Fate -> Fate
normFate (Atten (Q 0)) = Present
normFate f             = f

||| isQ = is this the quality field (Predicated allowed only there).
decodeFate : String -> Bool -> JValue -> Either String Fate
decodeFate path isQ v = case kOf v of
  Just "Present"    => map (const Present) (closed path ["k"] v)
  Just "Dropped"    => map (const Dropped) (closed path ["k"] v)
  Just "Attenuated" => do
    closed path ["k", "delta"] v
    case field "delta" v of
      Just d  => map (normFate . Atten) (decodeDelta (path ++ "/delta") d)
      Nothing => Left (path ++ ": Attenuated requires delta")
  Just "Predicated" => if isQ then map (const Predicated) (closed path ["k", "predicate"] v)
                              else Left (path ++ ": Predicated is well-formed only on the quality field")
  Just "Falsified"  => Left (path ++ ": deceptive Falsified is not writable (prevent profile)")
  Just other        => Left (path ++ ": unknown fate \"" ++ other ++ "\"")
  Nothing           => Left (path ++ ": fate missing \"k\"")

decodeBond : String -> JValue -> Either String Bond
decodeBond path v = case kOf v of
  Just "Intact"   => map (const Intact)   (closed path ["k"] v)
  Just "Withheld" => map (const Withheld) (closed path ["k"] v)
  Just "Severed"  => map (const Severed)  (closed path ["k"] v)
  Just "Misbound" => Left (path ++ ": deceptive Misbound is not writable (prevent profile)")
  Just other      => Left (path ++ ": unknown bond \"" ++ other ++ "\"")
  Nothing         => Left (path ++ ": bond missing \"k\"")

decodeMerge : String -> JValue -> Either String Merge
decodeMerge path v = case kOf v of
  Just "Single"    => map (const Single) (closed path ["k"] v)
  Just "Fused"     => do
    closed path ["k", "tau"] v
    case field "tau" v >>= asStr of
      Just t  => if t == "" then Left (path ++ ": Fused tag must be non-empty")
                            else Right Fused
      Nothing => Left (path ++ ": Fused requires a provenance tag (untagged merge)")
  Just "Conflated" => Left (path ++ ": deceptive Conflated is not writable (untagged merge)")
  Just other       => Left (path ++ ": unknown merge \"" ++ other ++ "\"")
  Nothing          => Left (path ++ ": merge missing \"k\"")

bearerAbsent : Fate -> Bool
bearerAbsent Dropped = True
bearerAbsent _       = False

reqField : String -> String -> JValue -> Either String JValue
reqField path k v = maybe (Left (path ++ ": missing \"" ++ k ++ "\"")) Right (field k v)

decodeGrade : String -> JValue -> Either String Grade
decodeGrade ePath v = do
  closed (ePath ++ "/grade") gradeKeys v
  fa <- reqField (ePath ++ "/grade") "fate" v
  closed (ePath ++ "/grade/fate") fateKeys fa
  q  <- reqField (ePath ++ "/grade/fate") "quality" fa >>= decodeFate (ePath ++ "/grade/fate/quality") True
  b  <- reqField (ePath ++ "/grade/fate") "bearer"  fa >>= decodeFate (ePath ++ "/grade/fate/bearer") False
  c  <- reqField (ePath ++ "/grade/fate") "context" fa >>= decodeFate (ePath ++ "/grade/fate/context") False
  r  <- reqField (ePath ++ "/grade/fate") "record"  fa >>= decodeFate (ePath ++ "/grade/fate/record") False
  bo <- reqField (ePath ++ "/grade") "bond"  v >>= decodeBond  (ePath ++ "/grade/bond")
  me <- reqField (ePath ++ "/grade") "merge" v >>= decodeMerge (ePath ++ "/grade/merge")
  -- HC-4: bond coherent with bearer presence.
  let coherent = if bearerAbsent b
                   then (case bo of Intact => False; _ => True)     -- absent: Withheld/Severed only
                   else (case bo of Intact => True;  _ => False)    -- present: Intact only
  if coherent then Right (MkGrade q b c r bo me)
              else Left (ePath ++ "/grade/bond: incoherent with the bearer's fate (HC-4)")

decodeNodeType : String -> Either String NodeType
decodeNodeType "Trope"           = Right NTrope
decodeNodeType "FloatingQuality" = Right NFloating
decodeNodeType "Codomain"        = Right NCodomain
decodeNodeType o = Left ("nodes: unknown type \"" ++ o ++ "\"")

||| An optional array of strings, in order. A missing field is the empty list;
||| a field that is not an array, or an entry that is not a string, is a fault:
||| a dropped entry would hide an input or a present field from every later check.
strList : String -> Maybe JValue -> Either String (List String)
strList _    Nothing  = Right []
strList path (Just j) = case asArr j of
  Nothing => Left (path ++ ": must be an array of strings")
  Just xs => traverse (\x => maybe (Left (path ++ ": entries must be strings")) Right (asStr x)) xs

||| The writable effects of the prevent profile (schema: the edge's effect enum).
writableEffects : List String
writableEffects = ["preserve", "project", "collapse", "detach", "attenuate", "fuse"]

decodeNode : JValue -> Either String Node
decodeNode v = do
  i  <- maybe (Left "nodes: missing id") Right (field "id" v >>= asStr)
  closed ("nodes/" ++ i) nodeKeys v
  ts <- maybe (Left ("nodes/" ++ i ++ ": missing type")) Right (field "type" v >>= asStr)
  ty <- decodeNodeType ts
  pres <- strList ("nodes/" ++ i ++ "/present") (field "present" v)
  -- FloatingQuality must not list a bearer field.
  case ty of
    NFloating => if elem "bearer" pres
                   then Left ("nodes/" ++ i ++ "/present: FloatingQuality may not list a bearer")
                   else Right (MkNode i ty pres)
    _ => Right (MkNode i ty pres)

||| The effect fixes the edge's shape, as the schema's if/then/else on "fuse"
||| does: fuse is the only two-instance effect, takes two distinct inputs, and
||| its grade must carry the labelled Fused merge (a Single there is false
||| singleness); every other effect takes exactly one input and blends nothing,
||| so its own merge is Single.
edgeShape : String -> String -> List String -> Grade -> Either String ()
edgeShape i "fuse" [a, b] (MkGrade _ _ _ _ _ Fused) =
  if a == b then Left ("edges/" ++ i ++ "/inputs: fuse takes two distinct inputs")
            else Right ()
edgeShape i "fuse" [_, _] _ =
  Left ("edges/" ++ i ++ "/grade/merge: fuse must carry a labelled Fused merge (false singleness)")
edgeShape i "fuse" _ _ = Left ("edges/" ++ i ++ "/inputs: fuse takes exactly two inputs")
edgeShape i _  [_] (MkGrade _ _ _ _ _ Single) = Right ()
edgeShape i ef [_] _ =
  Left ("edges/" ++ i ++ "/grade/merge: only fuse may carry a Fused merge; " ++ ef ++ " blends nothing")
edgeShape i ef _ _ = Left ("edges/" ++ i ++ "/inputs: " ++ ef ++ " takes exactly one input")

decodeEdge : JValue -> Either String Edge
decodeEdge v = do
  i  <- maybe (Left "edges: missing id") Right (field "id" v >>= asStr)
  closed ("edges/" ++ i) edgeKeys v
  ef <- maybe (Left ("edges/" ++ i ++ ": missing effect")) Right (field "effect" v >>= asStr)
  if elem ef writableEffects
     then Right ()
     else Left ("edges/" ++ i ++ "/effect: unknown effect \"" ++ ef ++ "\"")
  ins <- strList ("edges/" ++ i ++ "/inputs") (field "inputs" v)
  ou <- maybe (Left ("edges/" ++ i ++ ": missing output")) Right (field "output" v >>= asStr)
  g  <- maybe (Left ("edges/" ++ i ++ ": missing grade")) Right (field "grade" v)
        >>= decodeGrade ("edges/" ++ i)
  edgeShape i ef ins g
  Right (MkEdge i ef ins ou g)

floorFate : Maybe JValue -> String -> Either String (Maybe Fate)
floorFate Nothing  _ = Right Nothing
floorFate (Just o) k = case field k o of
  Just fv => map Just (decodeFate ("use_model/floor/fate/" ++ k) (k == "quality") fv)
  Nothing => Right Nothing

floorBond : JValue -> Either String (Maybe Bond)
floorBond v = case field "bond" v of
  Just bv => map Just (decodeBond "use_model/floor/bond" bv)
  Nothing => Right Nothing

floorMerge : JValue -> Either String (Maybe Merge)
floorMerge v = case field "merge" v of
  Just mv => map Just (decodeMerge "use_model/floor/merge" mv)
  Nothing => Right Nothing

||| The `fate` of a floor, when present, must be an object: reading any other
||| value as "no demand" would pass any grade.
floorFateObj : JValue -> Either String (Maybe JValue)
floorFateObj v = case field "fate" v of
  Nothing         => Right Nothing
  Just (JObj kvs) => Right (Just (JObj kvs))
  Just _          => Left "use_model/floor/fate: fate must be an object"

||| A floor that demands nothing is refused, not read as met (schema:
||| `minProperties: 1` on the floor and on its `fate`). The Bool is whether a
||| `fate` object was written.
floorDemands : Bool -> Floor -> Either String Floor
floorDemands True (MkFloor Nothing Nothing Nothing Nothing _ _) =
  Left "use_model/floor/fate: fate must demand at least one field"
floorDemands _ (MkFloor Nothing Nothing Nothing Nothing Nothing Nothing) =
  Left "use_model/floor: floor must demand at least one coordinate"
floorDemands _ fl = Right fl

decodeFloor : JValue -> Either String Floor
decodeFloor v@(JObj _) = do
  closed "use_model/floor" gradeKeys v
  fa <- floorFateObj v
  maybe (Right ()) (closed "use_model/floor/fate" fateKeys) fa
  q <- floorFate fa "quality"
  b <- floorFate fa "bearer"
  c <- floorFate fa "context"
  r <- floorFate fa "record"
  bo <- floorBond v
  me <- floorMerge v
  floorDemands (maybe False (const True) fa) (MkFloor q b c r bo me)
decodeFloor _ = Left "use_model/floor: floor must be an object"

mapM' : (a -> Either String b) -> List a -> Either String (List b)
mapM' f [] = Right []
mapM' f (x :: xs) = do y <- f x; ys <- mapM' f xs; Right (y :: ys)

||| Accepted document versions (IR 0.2, R-2026-07-07). "0.1" stays accepted:
||| the wire format is identical, and 0.1 documents are normalized and graded
||| under the same (0.2) semantics.
acceptedVersions : List String
acceptedVersions = ["0.1", "0.2"]

-- Structural validation (calculus: "Before grade accumulation, it MUST
-- validate the graph structure, rejecting unknown node references,
-- duplicate producers for a node, and cycles as validation faults").
-- Node IDs must also be unique. These faults MUST NOT produce a verdict:
-- accumulation treats a missing producer as grade ε, so without this
-- check an undeclared use_model.output silently returned p-sufficient.
-- Mirrors the Rust fast core (lib.rs::validate_graph).

dupOf : List String -> Maybe String
dupOf []        = Nothing
dupOf (x :: xs) = if elem x xs then Just x else dupOf xs

checkEdges : List String -> List (String, String) -> List Edge -> Either String ()
checkEdges _ _ [] = Right ()
checkEdges declared seen (e :: es) =
  if not (elem e.output declared)
     then Left ("edges/" ++ e.eid ++ "/output: undeclared node \"" ++ e.output ++ "\"")
     else case find (\i => not (elem i declared)) e.inputs of
            Just i  => Left ("edges/" ++ e.eid ++ "/inputs: undeclared node \"" ++ i ++ "\"")
            Nothing => case lookup e.output seen of
                         Just prev => Left ("edges/" ++ e.eid ++ "/output: node \"" ++ e.output
                                            ++ "\" already produced by edge \"" ++ prev ++ "\"")
                         Nothing   => checkEdges declared ((e.output, e.eid) :: seen) es

isProduced : List Edge -> String -> Bool
isProduced es n = any (\e => e.output == n) es

-- Kahn over every edge; True iff the producer graph is acyclic. Each round
-- emits every currently-ready edge, so `length es` rounds always suffice.
acyclic : Nat -> List Edge -> List Edge -> List String -> Bool
acyclic _ _ [] _ = True
acyclic Z _ _ _ = False
acyclic (S fuel) allEdges remaining emitted =
  case partition ready remaining of
    ([], _)       => False
    (rd, rest)    => acyclic fuel allEdges rest (map output rd ++ emitted)
  where
    ready : Edge -> Bool
    ready e = all (\i => not (isProduced allEdges i) || elem i emitted) e.inputs

validateGraph : List Node -> List Edge -> String -> Either String ()
validateGraph ns es ou =
  let declared = map nid ns in
  case dupOf declared of
    Just d  => Left ("nodes/" ++ d ++ ": duplicate node id")
    Nothing =>
      case dupOf (map eid es) of
        Just d => Left ("edges/" ++ d ++ ": duplicate edge id")
        Nothing =>
          if not (elem ou declared)
             then Left ("use_model/output: undeclared node \"" ++ ou ++ "\"")
             else do
               checkEdges declared [] es
               if acyclic (length es) es es []
                  then Right ()
                  else Left "edges: cycle in the producer graph"

export
decodeDoc : JValue -> Either String Document
decodeDoc v = do
  closed "document" docKeys v
  ver <- maybe (Left "missing \"version\"") Right (field "version" v >>= asStr)
  if elem ver acceptedVersions
     then Right ()
     else Left ("version: unsupported \"" ++ ver ++ "\" (accepted: 0.1, 0.2)")
  -- This repository serves the prevent profile only (schema: const "prevent").
  -- Mirrors the Rust fast core (lib.rs::dec_doc).
  case field "profile" v >>= asStr of
    Just "prevent" => Right ()
    Just p         => Left ("profile: unsupported \"" ++ p ++ "\" (expected prevent)")
    Nothing        => Left "profile: missing or non-string profile"
  ns <- maybe (Left "missing nodes") Right (field "nodes" v >>= asArr) >>= mapM' decodeNode
  es <- maybe (Left "missing edges") Right (field "edges" v >>= asArr) >>= mapM' decodeEdge
  um <- maybe (Left "missing use_model") Right (field "use_model" v)
  closed "use_model" useModelKeys um
  ou <- maybe (Left "use_model: missing output") Right (field "output" um >>= asStr)
  fl <- maybe (Left "use_model: missing floor") Right (field "floor" um) >>= decodeFloor
  validateGraph ns es ou
  Right (MkDocument ns es ou fl)
