module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Dirichlet divisor problem and Gauss circle problem: formal-conjectures' definitions

Copied verbatim from google-deepmind/formal-conjectures
(`DirichletDivisorProblem.lean` and `GaussCircleProblem.lean`, Apache-2.0).
Declared together in one module so auxiliary proof-cache names match `Palomar.Challenge`.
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

end GaussCircleProblem

end CircleSection
