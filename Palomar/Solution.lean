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

public import HardyOmegaFC.DivisorDirichlet
public import HardyOmegaFC.DivisorHardy
public import HardyOmegaFC.CircleHardy
public import GaussCircleUpper.ErrorLe
public import GaussCircleExact.ExactForm

/-!
# Solution: Dirichlet Divisor Problem and Gauss Circle Problem

Re-exports `DirichletDivisorProblem.divisor_error_dirichlet`,
`DirichletDivisorProblem.divisor_error_hardy`, and `GaussCircleProblem.error_not_isLittleO`
from `HardyOmegaFC`, and proves `GaussCircleProblem.error_le` and
`GaussCircleProblem.exact_form_floor` from `GaussCircleUpper` and `GaussCircleExact`.
-/

@[expose] public section

open Filter
open scoped Real Topology

namespace GaussCircleProblem

theorem error_le : ∀ᶠ r in atTop, |E r| ≤ 2 * √2 * π * r :=
  GaussCircleUpper.error_le_aux

theorem exact_form_floor (r : ℝ) (hr : 0 ≤ r) :
    N r = 1 + 4 * ∑' (i : ℕ), (⌊r ^ 2 / (4 * i + 1)⌋ - ⌊r ^ 2 / (4 * i + 3)⌋) :=
  GaussCircleExact.exact_form_floor_aux r hr

end GaussCircleProblem
