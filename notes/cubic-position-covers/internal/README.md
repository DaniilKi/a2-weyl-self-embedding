# Internal working notes cited by note 07 and its all-degree addendum

These are the author's working notes, produced with AI research agents during the research project. They are published here because [note 07](../07-cubic-position-covers.md) and its [all-degree addendum](../07-all-degree-position-addendum.md) cite them for steps of the argument, marked "(internal note†)", so that every cited step can be checked from this repository.

**Status.** These are working files, not refereed manuscripts. They record calculations, audits and replays as they were written, including intermediate wording and dates. Where a note and the manuscripts differ, the manuscripts state the claim and its scope.

**What was changed when copying.** Each file is a whole copy of the working file named below; the mathematics is unchanged. Links to other working files that are not published were turned into plain text of the form "(unpublished working file `NAME`)"; links to locally cached arXiv PDFs now point to arxiv.org; links to note 07, to the shipped Lean endpoint and between the notes in this folder were retargeted to the files in this repository.

## Files

| File | Title | Working-file origin |
|---|---|---|
| [ORDINARY_TARGET_CORNERS.md](ORDINARY_TARGET_CORNERS.md) | Ordinary target orders on a ramified cubic | `research/astra-dec05/cubic-descent/` |
| [ORDINARY_TARGET_CORNERS_AUDIT.md](ORDINARY_TARGET_CORNERS_AUDIT.md) | Referee audit of ordinary target corners | `research/astra-dec05/cubic-descent/` |
| [PRIMITIVE_QUARTIC_POSITION.md](PRIMITIVE_QUARTIC_POSITION.md) | Quartic rational position covers on the original longitudinal chart | `research/astra-dec05/cubic-descent/` |
| [PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md](PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md) | Independent audit of the quartic rational-position exclusion | `research/astra-dec05/cubic-descent/` |
| [CYCLIC_OMITTED_CYLINDER.md](CYCLIC_OMITTED_CYLINDER.md) | A missing divisor decides the one-omitted cyclic cubic after adjoining a cube root of unity | `research/astra-dec05/cubic-descent/` |
| [GALOIS_CYLINDER_SUBCOVER.md](GALOIS_CYLINDER_SUBCOVER.md) | A normal subcover forces a monomial position on the cylinder | `research/astra-dec05/cubic-descent/` |
| [ALL_DEGREE_COVERED_AUDIT.md](ALL_DEGREE_COVERED_AUDIT.md) | Degree-free audit of covered fibres and the one-exception step | `research/astra-dec05/cubic-descent/` |
| [BOUNDED_CYLINDER_FIBRE_AUDIT.md](BOUNDED_CYLINDER_FIBRE_AUDIT.md) | Independent audit of the bounded centre-fibre argument | `research/astra-dec05/cubic-descent/` |
| [ALL_DEGREE_POSITION.md](ALL_DEGREE_POSITION.md) | Rational position covers of every degree on the original longitudinal chart | `research/astra-dec05/cubic-descent/` |
| [RATIONAL_POSITION_COVERS.md](RATIONAL_POSITION_COVERS.md) | Rational position covers cannot give index three on this chart | `conjecture-E/agent3/` |
| [check_all_degree_glue.py](check_all_degree_glue.py) | Replay script: exact regeneration and the modular degree bound in a twisted degree-six cylinder (needs `python-flint` and `sympy`) | `research/astra-dec05/referee/` |
| [all_degree_glue_replay.txt](all_degree_glue_replay.txt) | Recorded output of that script | `research/astra-dec05/referee/` |

## Citation map

Each "(internal note†)" mark in the two manuscripts, in order of appearance. Unless a section is named, the whole file is cited.

| Manuscript | Where | Cited as | File and section |
|---|---|---|---|
| 07-cubic-position-covers.md | section "Addendum. Two branch values constrain the orders in a common polynomial chart" | Full argument | [ORDINARY_TARGET_CORNERS.md](ORDINARY_TARGET_CORNERS.md) |
| 07-cubic-position-covers.md | same section | Internal referee derivation and transfer hypotheses | [ORDINARY_TARGET_CORNERS_AUDIT.md](ORDINARY_TARGET_CORNERS_AUDIT.md) |
| 07-all-degree-position-addendum.md | "The position-cover theorem", paragraph "All fibres meet" | local twisted tensor estimate | [PRIMITIVE_QUARTIC_POSITION.md](PRIMITIVE_QUARTIC_POSITION.md) |
| 07-all-degree-position-addendum.md | same paragraph | independent audit | [PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md](PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md) |
| 07-all-degree-position-addendum.md | "The position-cover theorem", paragraph "A wholly missing fibre" | same-pair two-way Ore spread and étale centre calculation | [CYCLIC_OMITTED_CYLINDER.md](CYCLIC_OMITTED_CYLINDER.md) |
| 07-all-degree-position-addendum.md | same paragraph | cyclic subfield calculation | [GALOIS_CYLINDER_SUBCOVER.md](GALOIS_CYLINDER_SUBCOVER.md) |
| 07-all-degree-position-addendum.md | "The position-cover theorem", paragraph "Controls" | the quartic audit | [PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md](PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md) |
| 07-all-degree-position-addendum.md | section "Consequence without a preselected position generator" | existing intrinsic presentation | [RATIONAL_POSITION_COVERS.md](RATIONAL_POSITION_COVERS.md), paragraph "An intrinsic formulation" (in the section "The two irregular poles exclude the remaining non-Galois cubic") |
| 07-all-degree-position-addendum.md | same section, closing line | Independent audit of all covered fibres | [ALL_DEGREE_COVERED_AUDIT.md](ALL_DEGREE_COVERED_AUDIT.md) |
| 07-all-degree-position-addendum.md | same line | Independent audit of the bounded missing-fibre argument | [BOUNDED_CYLINDER_FIBRE_AUDIT.md](BOUNDED_CYLINDER_FIBRE_AUDIT.md) |
| 07-all-degree-position-addendum.md | "Checking the passage to an unspecified position", paragraph "Verdict, 5 December 2026" | assembled theorem | [ALL_DEGREE_POSITION.md](ALL_DEGREE_POSITION.md) |
| 07-all-degree-position-addendum.md | section "Regenerating the same field" | Intrinsic presentation | [RATIONAL_POSITION_COVERS.md](RATIONAL_POSITION_COVERS.md), paragraph "An intrinsic formulation" |
| 07-all-degree-position-addendum.md | same section, covered-fibre paragraph | Local orbit audit | [PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md](PRIMITIVE_QUARTIC_INDEPENDENT_AUDIT.md) |
| 07-all-degree-position-addendum.md | same paragraph | covered-fibre audit | [ALL_DEGREE_COVERED_AUDIT.md](ALL_DEGREE_COVERED_AUDIT.md) |
| 07-all-degree-position-addendum.md | section "Same-prime reduction and degree bounds" | Finite Ore spread and centre calculation | [CYCLIC_OMITTED_CYLINDER.md](CYCLIC_OMITTED_CYLINDER.md) |
| 07-all-degree-position-addendum.md | same section, transfer paragraph | Bounded-fibre audit | [BOUNDED_CYLINDER_FIBRE_AUDIT.md](BOUNDED_CYLINDER_FIBRE_AUDIT.md) |
| 07-all-degree-position-addendum.md | section "Exact controls for the two joins" | Independent replay | [check_all_degree_glue.py](check_all_degree_glue.py) |
| 07-all-degree-position-addendum.md | same section | observed results | [all_degree_glue_replay.txt](all_degree_glue_replay.txt) |

The notes in turn cite further working files of the project (other descent notes, the corner proof and its checker, and several `conjecture-E` notes). Those are not published; their names are kept as plain text so the provenance stays visible.
