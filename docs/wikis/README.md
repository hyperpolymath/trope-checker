<!--
SPDX-License-Identifier: CC-BY-SA-4.0
Copyright (c) Jonathan D.A. Jewell <j.d.a.jewell@open.ac.uk>
-->
# Project Wiki

The project wiki is a BerryWiki notebook, laid out as in `hyperpolymath/snifs`.
Its source is the [wiki directory](../../wiki/) at the repository root.
This file only points there.

* Each page is a Markdown file in `/wiki`. It starts with a hidden
  `<!-- berrywiki ... -->` block holding the page's `id`, `parent`, `position`,
  `kind` and `tags`. The `parent` ids form the page tree, rooted at `Home`.
* Pages link to each other with `[[Page-Name]]`.
* Documentation inside the repository stays AsciiDoc. Only the wiki is Markdown.

Status, 8 Dec 2026: the pages are *staged, not published*. The forge wiki
repository (`trope-checker.wiki`) was not attached when they were written. They
were not run through a BerryWiki check, because none was found in this
repository or in `snifs`; `_Sidebar.md` is therefore not generated. The page
ids follow the pattern used in `snifs` and were not minted by an ADR-008 tool.
`.machine_readable/root-allow.txt` describes `wiki/` as AsciiDoc source; these
pages are Markdown, as BerryWiki and the forge wiki need. That line wants
correcting, or the pages want converting: owner's call.

Facts in the wiki must match `docs/status/PROOF-STATUS.adoc` and
`CHANGELOG.adoc` on `main`. When they disagree, those files win.
