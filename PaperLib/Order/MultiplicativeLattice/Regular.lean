module

public import PaperLib.Order.MultiplicativeLattice.Basic

/-!
# Von Neumann Regular Multiplicative Lattices

This module develops the theory of von Neumann regular multiplicative lattices in the sense of
Alarcón, Anderson, and Jayaram (1995): multiplicative lattices in which every compact element is
complemented. In a compact-product-generated regular multiplicative lattice, multiplication
coincides with binary meet, every prime element is maximal, every element equals its radical, and
every element is a meet of maximal elements.

## Main declarations

- `MultiplicativeLattice.IsRegular`: predicate asserting that every compact element of a complete
  lattice is complemented (`IsComplemented`).
- `MultiplicativeLattice.isRegular_iff`: unfolding characterization of `IsRegular`.
- `MultiplicativeLattice.mul_eq_inf_of_isComplemented`: in a multiplicative lattice, any
  complemented element `c` satisfies `c * a = c ⊓ a`.
- `MultiplicativeLattice.mul_eq_inf_of_isRegular`: in a compact-product-generated regular
  multiplicative lattice, `a * b = a ⊓ b` for all `a, b`.
- `MultiplicativeLattice.isMaximal_of_isPrime_of_isRegular`: in a compact-product-generated
  regular multiplicative lattice, every prime element is maximal.
- `MultiplicativeLattice.radical_eq_self_of_isRegular`: in a compact-product-generated regular
  multiplicative lattice, `radical a = a` for all `a`.
- `MultiplicativeLattice.eq_sInf_isMaximal_of_isRegular`: Alarcón–Anderson–Jayaram
  representation theorem: every element of a compact-product-generated regular multiplicative
  lattice is the meet of all maximal elements above it.

## References

* Themba Dube, Amartya Goswami, *On $z$-elements of multiplicative lattices*, arXiv:2405.11670
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Quantale

namespace MultiplicativeLattice

section RegularDef

variable (L : Type*) [CompleteLattice L]

/-- A complete lattice `L` is *regular* (von Neumann regular) if every compact element of `L` is
complemented. -/
@[expose]
def IsRegular : Prop :=
  ∀ c : L, IsCompactElement c → IsComplemented c

/-- Unfolding characterization of `MultiplicativeLattice.IsRegular`. -/
theorem isRegular_iff : IsRegular L ↔ ∀ c : L, IsCompactElement c → IsComplemented c := Iff.rfl

end RegularDef

section ComplementedMul

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- A complemented element `c` of a multiplicative lattice satisfies `c * a = c ⊓ a` for all
`a : L`. -/
theorem mul_eq_inf_of_isComplemented {c : L} (hc : IsComplemented c) (a : L) :
    c * a = c ⊓ a := by
  obtain ⟨d, hcd⟩ := hc
  apply le_antisymm (mul_le_inf c a)
  calc
    c ⊓ a = (c ⊓ a) * ⊤ := (mul_top _).symm
    _ = (c ⊓ a) * (c ⊔ d) := by rw [hcd.sup_eq_top]
    _ = (c ⊓ a) * c ⊔ (c ⊓ a) * d := Quantale.mul_sup_distrib
    _ ≤ a * c ⊔ c * d :=
      sup_le_sup (mul_le_mul_left inf_le_right c) (mul_le_mul_left inf_le_left d)
    _ ≤ c * a ⊔ (c ⊓ d) := by rw [mul_comm a c]; exact sup_le_sup_left (mul_le_inf c d) _
    _ = c * a := by rw [hcd.inf_eq_bot, sup_bot_eq]

end ComplementedMul

section RegularTheorems

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
  [IsCompactlyGeneratedMul L]

/-- In a regular multiplicative lattice, multiplication coincides with meet: `a * b = a ⊓ b`. -/
theorem mul_eq_inf_of_isRegular (hreg : IsRegular L) (a b : L) : a * b = a ⊓ b := by
  apply le_antisymm (mul_le_inf a b)
  rw [le_iff_forall_isCompactElement]
  intro c hc hcab
  have hca : c ≤ a := hcab.trans inf_le_left
  have hcb : c ≤ b := hcab.trans inf_le_right
  calc
    c = c ⊓ c := (inf_idem c).symm
    _ = c * c := (mul_eq_inf_of_isComplemented (hreg c hc) c).symm
    _ ≤ a * b := mul_le_mul hca hcb

/-- In a regular multiplicative lattice, every prime element is maximal. -/
theorem isMaximal_of_isPrime_of_isRegular (hreg : IsRegular L) {p : L} (hp : IsPrime p) :
    IsMaximal p := by
  refine ⟨hp.1, fun x hpx hx ↦ ?_⟩
  apply le_antisymm hpx
  rw [le_iff_forall_isCompactElement]
  intro c hc hcx
  obtain ⟨d, hcd⟩ := hreg c hc
  have hmul : c * d ≤ p := by
    rw [mul_eq_inf_of_isRegular hreg, hcd.inf_eq_bot]
    exact bot_le
  rcases hp.2 c d hmul with hcp | hdp
  · exact hcp
  · exfalso
    apply hx.ne
    exact top_unique (hcd.sup_eq_top ▸ sup_le hcx (hdp.trans hpx))

/-- In a regular multiplicative lattice, every element equals its radical: `radical a = a`. -/
theorem radical_eq_self_of_isRegular (hreg : IsRegular L) (a : L) : radical a = a := by
  apply le_antisymm _ (le_radical a)
  refine sSup_le fun y ⟨_, n, hn, hyn⟩ ↦ ?_
  have hpow : ∀ k : ℕ, y ^ (k + 1) = y := by
    intro k
    induction k with
    | zero => exact pow_one y
    | succ k ih =>
      rw [pow_succ, ih, mul_eq_inf_of_isRegular hreg, inf_idem]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact (hpow k) ▸ hyn

/-- **Alarcón–Anderson–Jayaram representation**: in a regular multiplicative lattice
satisfying compact-product generation, every element is the meet of all maximal elements above
it. -/
theorem eq_sInf_isMaximal_of_isRegular (hreg : IsRegular L) (a : L) :
    a = sInf {m : L | IsMaximal m ∧ a ≤ m} := by
  have heq : {p : L | IsPrime p ∧ a ≤ p} = {m : L | IsMaximal m ∧ a ≤ m} := by
    ext p
    exact ⟨fun ⟨hp, hap⟩ ↦ ⟨isMaximal_of_isPrime_of_isRegular hreg hp, hap⟩,
      fun ⟨hm, ham⟩ ↦ ⟨hm.isPrime, ham⟩⟩
  rw [← heq, ← radical_eq_sInf_isPrime, radical_eq_self_of_isRegular hreg]

end RegularTheorems

end MultiplicativeLattice
