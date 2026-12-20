# Third-Party Notices

This repository contains an original Lean 4 formalization of Erdős Problem #1081
(`JSP-000898`, Odoni 1981) in `JSP000898/` and `JSP000898.lean`, together with
minimally sliced upstream library dependencies:

1. **OpenAI Math (`openai/math`)** — `OAI/`
   - Repository: https://github.com/openai/math
   - Upstream commit: `25d68c071b4859f800ddbe07a3d51f37830104d2`
   - License: Apache License 2.0
   - Usage: Minimal 99-file transitive dependency slice providing Tate's Thesis
     analytic continuation and nonvanishing of Hecke L-functions
     (`OAI.NumberTheory.Transcendence.Arith.Thesis.Nonvanishing`),
     Siegel's lower bound on quadratic Dirichlet L-functions (`OAI.LargePrimeGaps.quadratic_siegel`),
     and the Siegel–Walfisz theorem (`OAI.LargePrimeGaps.siegelWalfisz`).

2. **Mathlib4 (`leanprover-community/mathlib4`)**
   - Revision: `d13f23b723b8a846827a245b89c10fc7d3f11612` (declared in `lakefile.toml` and `lake-manifest.json`)
   - License: Apache License 2.0

3. **Formal Conjectures (`google-deepmind/formal-conjectures`)**
   - Reference statement: `FormalConjectures/ErdosProblems/1081.lean` and
     `FormalConjecturesForMathlib/Data/Nat/Full.lean`
   - License: Apache License 2.0
   - Usage: Exact statement definitions (`Nat.Full`, `Nat.Powerful`,
     `Erdos1081.IsSumOfTwoSquarefull`, `Erdos1081.A`, `Erdos1081.erdos_1081`) reproduced
     for semantic fidelity.
