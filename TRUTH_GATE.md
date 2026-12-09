# TRUTH GATE: read this first

Author: Benjamin Stanley Frohman. This file is the root instruction for every person and every
automated agent that touches this repository. The Truth Gate is the highest and final gate: only
true, honestly proved theorems pass it. **Nothing from this repository is published, released,
deposited on Zenodo, cited or claimed unless the `truth-gate` check is green on the exact commit being
cited.**

## The vacuity trap

A paper states its claim in English. Lean can check `formal_claim ↔ paper_claim` only once
`paper_claim` is itself written in Lean. If `paper_claim` were defined to be `formal_claim`, or unfolded
to it, or aliased it, `intended_correspondence` would be `Iff.rfl`: it would prove nothing, and the gate
would pass anything. That is forbidden.

## The lock

`LerayClay/Semantics.lean` holds, **for every theorem that Section 3 of the paper states as
Lean-checked** (29 entries, one per theorem, including the components of the spectrum statement):

* `paper_claim_<id>`: an independent transcription of the quoted statement. Its doc comment carries the
  quote(s) verbatim from `paper/leray-clay-companion.tex`, the paper path and its sha256, and the section.
  It is written only in the core vocabulary declared in the `PAPER TRANSCRIPTION` region (`Rat`, `Prod`,
  and the paper's own `P_k`, `Π_k`, `[k]ₓ`, dot and cross product), and never mentions `V3`, `M3`,
  `lerayMultiplier`, `pressureSymbol`, `crossMat`, the named hypotheses, or `formal_claim`;
* `formal_claim_<id>`: the statement of the theorem in `LerayClay/Symbol.lean`;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions by
  transport across an explicit bridge between the two vocabularies (never `Iff.rfl`, `rfl` or `id`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as `(intended_correspondence_<id>).mp`
  of the Lean theorem.

Conditional statements keep every hypothesis explicit on both sides (`k ≠ 0`, `k · w = 0`, `(a,b,c) ≠ 0`).
`truth-gate.lock.json` records the paper sha256, the sha256 of every statement and proof block, the
transcription region and the quotes. Changing a locked statement needs the author's explicit approval and a
new lock. Never edit `Semantics.lean` or the lock to make the gate pass: a mismatch stays red and is reported.

## What `scripts/verify-lock.sh` rejects

* a missing lock or semantics file; a `paper_claim` that mentions the development's constants or
  `formal_claim`, or whose text equals the formal statement's text;
* a correspondence proved by `rfl`/`Iff.rfl`/`id`, or not proved in both directions; a public theorem not
  obtained via `.mp`;
* a quote that is not verbatim in the paper and in `Semantics.lean`; a paper or hash mismatch;
* a theorem that Section 3 lists as Lean-checked but that has no lock entry (and a lock entry that Section 3
  does not state);
* `sorry`, `admit`, `native_decide`, custom `axiom`, `unsafe`, `opaque`, `implemented_by` anywhere in the Lean
  sources; a failed `lake build`;
* any public theorem whose `#print axioms` is not a subset of `propext`, `Classical.choice`, `Quot.sound`, or
  that has `sorryAx`.

There are no skip lists and no `|| true`.

## Approval status

The 29 `paper_claim` transcriptions are **APPROVED** (`truth-gate.lock.json`, field `approval`), under the
author's standing rule of Nov 24, 2026, 3:31 AM CT: "if the statments match and the matching statement
typechecked/machine checked through the lean kernel as passing then i approve, merge it" (and "the final call is
leans kernel"). Both conditions hold for every entry: the quoted paper statement matches its Lean theorem
(kernel-checked `intended_correspondence`), and the official kernel-certificate and truth-gate runs are green on
merge `a24e0f0` (runs 48271329650 and 48271326949), with 0 sorry, 0 sorryAx and only propext, Classical.choice,
Quot.sound. The kernel certifies only that the Lean development proves the locked, independently transcribed
statements. Changing a locked statement needs a new lock.

## Rule for new theorems

A theorem added to the package and stated in the paper as Lean-checked gets its lock entry in the same pull
request (the gate fails otherwise).
