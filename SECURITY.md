# Security policy

This repository contains an expository LaTeX note and a Lean 4 package with no dependencies and no
executable service, so the realistic security surface is small: the CI configuration under
`.github/workflows/`, the helper scripts under `scripts/`, and the integrity of the formal claims.

## Reporting a vulnerability

Please report privately, not in a public issue:

* GitHub: use **Security → Report a vulnerability** (private vulnerability reporting) on
  <https://github.com/BenFrohman/leray-clay-companion>, or
* contact the author, Benjamin Stanley Frohman (ORCID
  [0009-0006-7068-3718](https://orcid.org/0009-0006-7068-3718)), via X.com
  [@Investor0x](https://x.com/Investor0x).

Expect an acknowledgement within a few days. Reports that are in scope:

* a flaw in a workflow or script that could leak secrets or run untrusted code (workflows use
  `permissions: contents: read` and no secrets);
* a way to make the Truth Gate or the kernel certificate pass without the formal statements being proved
  (for example a hidden `sorry`, a custom axiom, `native_decide`, or a `paper_claim` that aliases its
  `formal_claim`);
* a mismatch between a paper statement quoted in the lock and the Lean statement it is tied to.

## Supported versions

Only the latest commit on `main` and the most recent tagged release are maintained.

## Scope note

The paper is classical and expository; it does not claim any result on the Clay Navier–Stokes problem.
