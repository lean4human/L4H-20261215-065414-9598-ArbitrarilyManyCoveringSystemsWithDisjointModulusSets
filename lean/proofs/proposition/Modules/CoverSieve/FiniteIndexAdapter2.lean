import Mathlib

/- Adapted from https://github.com/linrock/math-proofs/tree/7caa4144741e10f96cf79d6f7313a0efd9a18b67/erdos-2/Proofs/FiniteIndexAdapter2.lean

MIT License

Copyright (c) 2026 Linmiao Xu

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Finite-set to arbitrary-finite-index adapter

Transfers the uniform noncoverage bound on finite sets `D : Finset ℕ` of
moduli above `B` to arbitrary finite indexed families `m : ι → ℕ` of distinct
positive moduli.
-/

namespace Erdos2.FiniteIndex

/-- Finite-modulus-set noncoverage with one residue assigned to each modulus. -/
def FiniteSetNoncoveringBound : Prop :=
  ∃ B : ℕ, ∀ D : Finset ℕ, (∀ d ∈ D, B < d) → ∀ r : ℕ → ℤ,
    ∃ z : ℤ, ∀ d ∈ D, ¬Int.ModEq (d : ℤ) (r d) z

/-- Literal numerical consumer required by the ideal statement adapter. -/
def UniformNumericalBound : Prop :=
  ∃ B : ℕ, ∀ {ι : Type} [Fintype ι] (m : ι → ℕ) (r : ι → ℤ),
    Function.Injective m → (∀ i, 0 < m i) →
    (∀ z : ℤ, ∃ i, Int.ModEq (m i : ℤ) (r i) z) →
    ∃ i, m i ≤ B

/-- Transfer the finite-set core to arbitrary finite indexed covering systems.
The supplied positivity hypothesis is retained verbatim in the consumer. -/
theorem uniformNumericalBound_of_finiteSetNoncovering
    (hnoncovering : FiniteSetNoncoveringBound) : UniformNumericalBound := by
  classical
  obtain ⟨B, hB⟩ := hnoncovering
  refine ⟨B, ?_⟩
  intro ι _ m r hinj _hpos hcover
  by_contra hsmall
  have hlarge : ∀ i, B < m i := by
    intro i
    by_contra hi
    exact hsmall ⟨i, Nat.le_of_not_gt hi⟩
  let D : Finset ℕ := Finset.univ.image m
  let R : ℕ → ℤ := Function.extend m r (fun _ => 0)
  have hD : ∀ d ∈ D, B < d := by
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact hlarge i
  obtain ⟨z, hz⟩ := hB D hD R
  obtain ⟨i, hi⟩ := hcover z
  have hmem : m i ∈ D := Finset.mem_image_of_mem m (Finset.mem_univ i)
  have hR : R (m i) = r i := hinj.extend_apply r (fun _ => 0) i
  apply hz (m i) hmem
  simpa only [hR] using hi

end Erdos2.FiniteIndex
