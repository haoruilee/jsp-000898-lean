/-
Copyright 2026 haoruilee.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import JSP000898


/-!
# Independent Pure-Mathlib Semantic Bridge for JSP-000898 (Erdős Problem #1081 / Odoni 1981)

Verifies that the main theorem `Erdos1081.erdos_1081` implies the exact textbook
**pure-`Mathlib` statement** whose theorem signature refers to **zero** `JSP000898`,
`Erdos1081`, `Nat.Full`, `Nat.Powerful`, or `OAI` definitions:

- A positive integer `m` is squarefull (powerful) iff `∀ p ∈ m.primeFactors, p ^ 2 ∣ m`.
- `n` is a sum of two positive squarefull numbers iff
  `∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
    (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧ n = a + b`.
- `A(x)` is `{n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ ...}.ncard`.
- There is no `c > 0` such that `(fun x : ℝ ↦ (A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x)`.
-/

@[expose] public section

namespace JSP000898Audit

open Filter Asymptotics

/-- **Pure-Mathlib Statement of Erdős Problem #1081 (`JSP-000898`)**
(using zero `JSP000898`, `Erdos1081`, `Nat.Full`, `Nat.Powerful`, or `OAI` definitions
in its signature). -/
theorem ambient_erdos_1081_pure_mathlib :
    ¬ ∃ c > (0 : ℝ),
      (fun x : ℝ ↦
        ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧
          ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
            (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
            (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
            n = a + b}.ncard : ℝ))
      ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x) :=
  Erdos1081.erdos_1081

/-- **Pure-Mathlib Verification of `2 = 1 + 1`** as a sum of two positive powerful numbers. -/
theorem ambient_isSumOfTwoSquarefull_two :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (∀ p ∈ a.primeFactors, p ^ 2 ∣ a) ∧
      (∀ p ∈ b.primeFactors, p ^ 2 ∣ b) ∧
      2 = a + b :=
  Erdos1081.isSumOfTwoSquarefull_two

/-- info: 'Erdos1081.erdos_1081' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1081.erdos_1081

/-- info: 'Erdos1081.isSumOfTwoSquarefull_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1081.isSumOfTwoSquarefull_two

/-- info: 'JSP000898.erdos_1081' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms JSP000898.erdos_1081

/-- info: 'JSP000898Audit.ambient_erdos_1081_pure_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_erdos_1081_pure_mathlib

/-- info: 'JSP000898Audit.ambient_isSumOfTwoSquarefull_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ambient_isSumOfTwoSquarefull_two

end JSP000898Audit
