/-
Copyright 2026 The Formal Conjectures Authors.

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

/- Statement adapted from FormalConjectures/ErdosProblems/1187.lean,
   commit 2512c4587496855544953c73874432e58fa3ab6d.
   The proof and supporting lemmas are new to this file. -/

import JSP992.Definitions

namespace JSP992

/-- Two adjacent integers of each color in a period of four. -/
def stripe (z : ℤ) : Bool := decide (z % 4 < 2)

/-- On a monochromatic three-term progression the step must be divisible by four. -/
theorem stripe_rigidity {x d : ℤ}
    (h1 : stripe x = stripe (x + d)) (h2 : stripe x = stripe (x + d + d)) :
    4 ∣ d := by
  simp only [stripe, decide_eq_decide] at h1 h2
  omega

/-- One fixed binary coloring works simultaneously for every length at least three. -/
theorem avoids_all (k : ℕ) (hk : 3 ≤ k) (x : ℤ) (p : ℕ) (hp : p.Prime)
    (S : Set ℤ) (hs : S.IsAPOfLengthWith k x p) :
    ¬ ∃ γ : Bool, ∀ t ∈ S, stripe t = γ := by
  rintro ⟨γ, hγ⟩
  have col (i : ℕ) (hi : i < k) : stripe (x + i • (p : ℤ)) = γ := by
    apply hγ
    rw [hs.2]
    exact ⟨i, Nat.cast_lt.mpr hi, rfl⟩
  have c0 : stripe x = γ := by simpa using col 0 (by omega)
  have c1 : stripe (x + p) = γ := by simpa using col 1 (by omega)
  have c2 : stripe (x + p + p) = γ := by
    simpa [two_smul, two_mul, add_assoc] using col 2 (by omega)
  have h4 : (4 : ℤ) ∣ (p : ℤ) := stripe_rigidity (c0.trans c1.symm) (c0.trans c2.symm)
  have h4' : 4 ∣ p := by exact_mod_cast h4
  have h2 : 2 ∣ p := dvd_trans (by decide : 2 ∣ 4) h4'
  have hsmall := (Nat.dvd_prime hp).mp h2
  omega

end JSP992

namespace Erdos1187

/-- Second question of Erdős 1187, in the formal-conjectures quantifier order. -/
theorem erdos_1187.parts.ii : ¬ ∀ k : ℕ, 3 ≤ k →
    ∀ (κ : Type) [Finite κ] (c : ℤ → κ), ∃ (a : ℤ) (p : ℕ) (S : Set ℤ), p.Prime ∧
      S.IsAPOfLengthWith k a p ∧ ∃ γ : κ, ∀ n ∈ S, c n = γ := by
  intro h
  obtain ⟨x, p, S, hp, hs, hm⟩ := h 3 le_rfl Bool JSP992.stripe
  exact JSP992.avoids_all 3 le_rfl x p hp S hs hm

end Erdos1187
