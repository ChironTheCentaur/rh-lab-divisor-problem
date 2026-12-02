/-
Copyright 2025-2026 The Formal Conjectures Authors.
Copyright 2026 Skyler Niedzielski.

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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Challenge: Dirichlet Divisor Problem and Gauss Circle Problem

Verbatim statements from `google-deepmind/formal-conjectures`:
- `FormalConjectures/Wikipedia/DirichletDivisorProblem.lean` (`divisor_error_dirichlet`, `divisor_error_hardy`)
- `FormalConjectures/Wikipedia/GaussCircleProblem.lean` (`error_le`, `error_not_isLittleO`, `exact_form_floor`)
-/

@[expose] public section

section DivisorSection

open Filter Asymptotics Real

namespace DirichletDivisorProblem

/-- The divisor summatory function `D(x) = ∑_{n ≤ x} d(n)`. -/
noncomputable def divisorSummatory (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.divisors.card : ℝ)

/-- The error term `Δ(x) = D(x) - x log x - (2γ - 1) x`. -/
noncomputable def divisorError (x : ℝ) : ℝ :=
  divisorSummatory x - x * Real.log x - (2 * eulerMascheroniConstant - 1) * x

/-- Dirichlet's bound [Di49]: `Δ(x) = O(x^(1/2))`. -/
theorem divisor_error_dirichlet :
    divisorError =O[atTop] fun x => Real.sqrt x := by
  sorry

/-- Hardy's lower bound [Ha16]: `Δ(x)` is not `o(x^(1/4))`. -/
theorem divisor_error_hardy :
    ¬ (divisorError =o[atTop] fun x => x ^ ((1 : ℝ) / 4)) := by
  sorry

end DirichletDivisorProblem

end DivisorSection

section CircleSection

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open Filter
open scoped EuclideanGeometry Real Topology

namespace GaussCircleProblem

/-- Number of lattice points `(m, n) ∈ ℤ²` inside the closed ball of radius `r`. -/
noncomputable abbrev N (r : ℝ) : ℕ :=
  { (m, n) : ℤ × ℤ | !₂[↑m, ↑n] ∈ Metric.closedBall (0 : ℝ²) r }.ncard

/-- Error term `E(r) = N(r) - π r^2`. -/
noncomputable abbrev E (r : ℝ) : ℝ := N r - π * r ^ 2

/-- Gauss's upper bound: `|E(r)| ≤ 2 √2 π r` for sufficiently large `r`. -/
theorem error_le : ∀ᶠ r in atTop, |E r| ≤ 2 * √2 * π * r := by
  sorry

/-- Hardy–Landau lower bound: `E(r) ≠ o(r^(1/2) (log r)^(1/4))`. -/
theorem error_not_isLittleO : ¬E =o[atTop] (fun r => √r * √√r.log) := by
  sorry

/-- Jacobi–Dirichlet exact floor sum formula for `N(r)`. -/
theorem exact_form_floor (r : ℝ) (hr : 0 ≤ r) :
    N r = 1 + 4 * ∑' (i : ℕ), (⌊r ^ 2 / (4 * i + 1)⌋ - ⌊r ^ 2 / (4 * i + 3)⌋) := by
  sorry

end GaussCircleProblem

end CircleSection
