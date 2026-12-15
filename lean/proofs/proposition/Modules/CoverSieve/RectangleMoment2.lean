import CoverSieve.FractionRectangle2
import CoverSieve.MomentBound2

/- Adapted from https://github.com/linrock/math-proofs/tree/7caa4144741e10f96cf79d6f7313a0efd9a18b67/erdos-2/Proofs/RectangleMoment2.lean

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
# Second-moment bound for bad fibers of rectangle families

Specializes the weighted indicator square expansion (`second_moment_le_pair_intersections`)
to the bad fiber fractions `fraction (badFiber S T x)` of a product rectangle
family.
-/

namespace Erdos2.Rectangles

open Finset

theorem rectangle_second_moment_le {Ω β I : Type*}
    [Fintype Ω] [Fintype β] [Fintype I] [DecidableEq Ω] [DecidableEq β]
    [Nonempty β] (w : Ω → ℝ) (S : I → Finset Ω) (T : I → Finset β)
    (H : I → I → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hH : ∀ i j, (∑ x ∈ S i ∩ S j, w x) ≤ H i j) :
    (∑ x, w x * (fraction (badFiber S T x)) ^ 2) ≤
      ∑ i, ∑ j, fraction (T i) * fraction (T j) * H i j := by
  exact Erdos2.Moments.second_moment_le_pair_intersections w
    (fun i => fraction (T i)) S (fun x => fraction (badFiber S T x)) H hw
    (fun i => fraction_nonneg (T i))
    (fun x => fraction_nonneg (badFiber S T x))
    (fun x => badFiber_fraction_le S T x) hH

end Erdos2.Rectangles
