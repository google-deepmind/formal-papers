module

public import PaperLib.GroupTheory.Finite.PrimePowerCovering
public import PaperLib.RepresentationTheory.Character.Determinant
public import PaperLib.RepresentationTheory.Induction.Gallagher

import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.RepresentationTheory.Character.Center
import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Order.Atoms.Finite
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.CharacterTable.Degree.Basic
import TauCeti.RepresentationTheory.CharacterTable.Degree.Center
import TauCeti.RepresentationTheory.CharacterTable.Values

/-!
# Prime-Power Character Vanishing and Clifford–Determinant $p$-Group Extensions

This module develops prime-power character-vanishing degree divisibility, normal-subgroup coset
character-sum vanishing, and Isaacs's canonical Clifford–determinant extension of invariant simple
representations across finite $p$-group quotients, all proved under standard Lean axioms:

1. **Prime-power character vanishing and degree divisibility**: if $g^{p^k} = 1$ for a prime $p$
   (in particular, if $g$ is a $p$-element) and a finite-dimensional complex representation $\rho$
   has $\chi_\rho(g) = 0$, then $p \mid \dim_{\mathbb{C}} V$, proved by expressing $\chi_\rho(g)$
   as a sum of $p^k$-th roots of unity and evaluating $\Phi_{p^k}(1) = p$ in $\mathbb{Z}$.
2. **Normal-subgroup coset character-sum vanishing**: if $N \trianglelefteq G$ is a finite normal
   subgroup not contained in the kernel of a finite-dimensional irreducible representation $\rho$,
   then $\sum_{n \in N} \chi_\rho(x n) = 0$ for every $x \in G$; in characteristic zero, if $x n$
   is conjugate to $x$ for every $n \in N$, then $\chi_\rho(x) = 0$.
3. **Canonical Clifford–determinant extension across $p$-group quotients**: if $H / L$ is a finite
   $p$-group and $A$ is a simple complex representation of $L$ with full inertia in $H$,
   $p \nmid \dim_{\mathbb{C}} A$, and $p \nmid \mathrm{ord}(\det_A)$, then $A$ admits a unique
   extension to $H$ (on the nose on the underlying carrier, and up to isomorphism in `FDRep ℂ H`)
   whose determinant character has order prime to $p$.
4. **Domain-authentic witness on $\mathrm{Sym}(3)$**: the unique degree-$2$ complex irreducible
   character of $\mathrm{Sym}(3)$ vanishes at the $2$-element transposition $(0\;1)$ via the coset
   $(0\;1) A_3$, witnessing prime-power character-vanishing degree divisibility ($2 \mid 2$).

## Main declarations

* `Representation.dvd_finrank_of_pow_prime_pow_eq_one_of_character_eq_zero`,
  `Representation.dvd_finrank_of_isPrimePowerElement_of_character_eq_zero`,
  `FDRep.dvd_finrank_of_pow_prime_pow_eq_one_of_character_eq_zero`,
  `FDRep.dvd_finrank_of_isPrimePowerElement_of_character_eq_zero`,
  `Group.dvd_characterDegree_of_isPrimePowerElement_of_irreducibleCharacter_eq_zero`.
* `Representation.sum_character_mul_normal_eq_zero_of_not_le_ker`,
  `FDRep.sum_character_mul_normal_eq_zero_of_not_le_ker`,
  `Representation.character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker`,
  `FDRep.character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker`.
* `Representation.existsUnique_extension_of_isPGroup_quotient`,
  `FDRep.exists_simple_extension_of_isPGroup_quotient`,
  `FDRep.nonempty_iso_of_extension_of_isPGroup_quotient`.
* `Group.exists_irreducibleCharacter_swap_eq_zero_perm_fin_three`.

## Source correspondence

* I. M. Isaacs, *Character Theory of Finite Groups*, AMS Chelsea (1976), Cor. 6.27 and Thm. 6.28.

## References

* Antonio Beltrán, María José Felipe, Carmen Melchor, *An Arad and Fisman's theorem on products
  of conjugacy classes revisited*, arXiv:2410.02393 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory
open scoped IsMulCommutative Pointwise

universe u v

/-! ### 1. Prime-Power Character Vanishing and Degree Divisibility -/

section PrimePowerVanishing

private lemma exists_int_poly_aeval_eq_sum_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ n) : ∀ (s : Multiset ℂ), (∀ ξ ∈ s, ξ ^ n = 1) →
      ∃ P : Polynomial ℤ, Polynomial.aeval ζ P = s.sum ∧ Polynomial.eval 1 P = (s.card : ℤ) :=
  fun s ↦ Multiset.induction_on s (fun _ ↦ ⟨0, by simp, by simp⟩) fun a t ih hmem ↦ by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (hmem a (Multiset.mem_cons_self a t))
    obtain ⟨Q, hQ_aeval, hQ_eval⟩ := ih fun ξ hξ ↦ hmem ξ (Multiset.mem_cons_of_mem hξ)
    exact ⟨Polynomial.X ^ i + Q, by simp [map_add, hQ_aeval],
      by simp [Polynomial.eval_add, hQ_eval, add_comm]⟩

namespace Representation

/-- **Prime-power character vanishing implies degree divisibility.** If `ρ` is a finite-dimensional
complex representation of a monoid `G`, `p` is prime, `g ^ (p ^ k) = 1`, and `ρ.character g = 0`,
then `p` divides `Module.finrank ℂ V`. -/
theorem dvd_finrank_of_pow_prime_pow_eq_one_of_character_eq_zero
    {G : Type u} {V : Type v} [Monoid G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {p k : ℕ} (hp : p.Prime) {g : G}
    (hg : g ^ (p ^ k) = 1) (hchar : ρ.character g = 0) : p ∣ Module.finrank ℂ V := by
  rcases k with _ | m
  · rw [pow_zero, pow_one] at hg; subst hg
    rw [ρ.char_one, Nat.cast_eq_zero] at hchar; exact hchar ▸ dvd_zero p
  · have : Fact p.Prime := ⟨hp⟩
    let n : ℕ := p ^ (m + 1)
    have hn_pos : 0 < n := pow_pos hp.pos (m + 1)
    have : NeZero n := ⟨hn_pos.ne'⟩
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn_pos.ne'
    obtain ⟨s, hs_card, hs_pow, hs_sum⟩ := ρ.exists_multiset_rootsOfUnity_char_eq_sum (n := n) hg
    obtain ⟨P, hP_aeval, hP_eval⟩ := exists_int_poly_aeval_eq_sum_of_isPrimitiveRoot hζ s hs_pow
    have hP_zero : Polynomial.aeval ζ P = 0 := by rw [hP_aeval, ← hs_sum, hchar]
    have hdvd_poly : Polynomial.cyclotomic n ℤ ∣ P := by
      rw [Polynomial.cyclotomic_eq_minpoly hζ hn_pos]
      exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn_pos) hP_zero
    have hdvd_int : Polynomial.eval 1 (Polynomial.cyclotomic (p ^ (m + 1)) ℤ) ∣
        Polynomial.eval 1 P := map_dvd (Polynomial.evalRingHom (1 : ℤ)) hdvd_poly
    rw [Polynomial.eval_one_cyclotomic_prime_pow m, hP_eval, hs_card] at hdvd_int
    exact Int.ofNat_dvd.mp hdvd_int

/-- If `x` is a $p$-element (`Group.IsPrimePowerElement p x`) of a group `G` and a
finite-dimensional complex representation `ρ` vanishes at `x`, then `p ∣ Module.finrank ℂ V`. -/
theorem dvd_finrank_of_isPrimePowerElement_of_character_eq_zero
    {G : Type u} {V : Type v} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) {p : ℕ} {x : G}
    (hx : Group.IsPrimePowerElement p x) (hchar : ρ.character x = 0) : p ∣ Module.finrank ℂ V := by
  obtain ⟨hp, k, hk⟩ := hx
  exact ρ.dvd_finrank_of_pow_prime_pow_eq_one_of_character_eq_zero hp
    (hk ▸ pow_orderOf_eq_one x) hchar

end Representation

namespace FDRep

/-- Bundled `FDRep` form of
`Representation.dvd_finrank_of_pow_prime_pow_eq_one_of_character_eq_zero`. -/
theorem dvd_finrank_of_pow_prime_pow_eq_one_of_character_eq_zero
    {G : Type u} [Monoid G] (W : FDRep ℂ G) {p k : ℕ} (hp : p.Prime) {g : G}
    (hg : g ^ (p ^ k) = 1) (hchar : W.character g = 0) : p ∣ Module.finrank ℂ W :=
  Representation.dvd_finrank_of_pow_prime_pow_eq_one_of_character_eq_zero W.ρ hp hg hchar

/-- Bundled `FDRep` form of
`Representation.dvd_finrank_of_isPrimePowerElement_of_character_eq_zero`. -/
theorem dvd_finrank_of_isPrimePowerElement_of_character_eq_zero
    {G : Type u} [Group G] (W : FDRep ℂ G) {p : ℕ} {x : G}
    (hx : Group.IsPrimePowerElement p x) (hchar : W.character x = 0) : p ∣ Module.finrank ℂ W :=
  Representation.dvd_finrank_of_isPrimePowerElement_of_character_eq_zero W.ρ hx hchar

end FDRep

namespace Group

/-- On any finite group `G`, if an enumerated complex irreducible character vanishes at a
`p`-element `x`, then `p` divides its degree `TauCeti.characterDegree ℂ i`. -/
theorem dvd_characterDegree_of_isPrimePowerElement_of_irreducibleCharacter_eq_zero
    {G : Type u} [Group G] [Finite G] {p : ℕ} {x : G}
    (hx : Group.IsPrimePowerElement p x) {i : Fin (Nat.card (ConjClasses G))}
    (hchar : TauCeti.irreducibleCharacter ℂ i x = 0) : p ∣ TauCeti.characterDegree ℂ i := by
  have hdvd :=
    (TauCeti.irreducibleRepresentation ℂ i).dvd_finrank_of_isPrimePowerElement_of_character_eq_zero
      hx (by rwa [TauCeti.character_irreducibleRepresentation])
  simpa using hdvd

end Group

end PrimePowerVanishing

/-! ### 2. Normal-Subgroup Coset Character-Sum Vanishing -/

section NormalCosetVanishing

namespace Representation

/-- **Normal-subgroup coset character-sum vanishing.** For an irreducible representation `ρ` of a
group `G` over a field `k` and a finite normal subgroup `N ◁ G` with `¬ N ≤ ρ.ker`, the character
sum across every coset `x N` vanishes: `∑ n : N, ρ.character (x * n) = 0`. -/
theorem sum_character_mul_normal_eq_zero_of_not_le_ker
    {k : Type*} {G : Type u} {V : Type v} [Field k] [Group G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] (N : Subgroup G) [N.Normal] [Fintype N]
    (hN : ¬ N ≤ ρ.ker) (x : G) : ∑ n : N, ρ.character (x * (n : G)) = 0 := by
  let W : Subrepresentation ρ :=
    { toSubmodule :=
        { carrier := {v : V | ∀ n : N, ρ (n : G) v = v}
          add_mem' := fun {u w} hu hw n ↦ by
            simp only [Set.mem_ofPred_eq] at hu hw ⊢; rw [map_add, hu n, hw n]
          zero_mem' := fun _ ↦ map_zero _
          smul_mem' := fun c {v} hv n ↦ by
            simp only [Set.mem_ofPred_eq] at hv ⊢; rw [map_smul, hv n] }
      apply_mem_toSubmodule := fun g {v} hv n ↦ by
        simp only [Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq] at hv ⊢
        let n' : N := ⟨g⁻¹ * (n : G) * g, Subgroup.Normal.conj_mem' ‹N.Normal› (n : G) n.property g⟩
        have hgn : (n : G) * g = g * (n' : G) := by simp [n', mul_assoc]
        calc
          ρ (n : G) (ρ g v) = ρ ((n : G) * g) v := by rw [map_mul, Module.End.mul_eq_comp]; rfl
          _ = ρ g (ρ (n' : G) v) := by rw [hgn, map_mul, Module.End.mul_eq_comp]; rfl
          _ = ρ g v := by rw [hv n'] }
  have hW_bot : W = ⊥ := by
    rcases IsSimpleOrder.eq_bot_or_eq_top W with hbot | htop
    · exact hbot
    · refine False.elim (hN fun n hn ↦ MonoidHom.mem_ker.mpr (LinearMap.ext fun v ↦ ?_))
      have hv : v ∈ W.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      exact hv ⟨n, hn⟩
  let S : V →ₗ[k] V := ∑ n : N, ρ (n : G)
  have hS_zero : S = 0 := LinearMap.ext fun v ↦ by
    have hvW : S v ∈ W.toSubmodule := fun m ↦ by
      simp only [S, LinearMap.sum_apply, map_sum]
      have hmul (n : N) : ρ (m : G) (ρ (n : G) v) = ρ ((m * n : N) : G) v := by
        rw [Subgroup.coe_mul, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]
      simp_rw [hmul]; exact Fintype.sum_equiv (Equiv.mulLeft m) _ _ fun _ ↦ rfl
    rwa [hW_bot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hvW
  have hcomp : ρ x ∘ₗ S = ∑ n : N, ρ (x * (n : G)) := by
    ext v; simp [S, LinearMap.sum_apply, map_sum, map_mul, Module.End.mul_eq_comp]
  calc
    ∑ n : N, ρ.character (x * (n : G))
        = LinearMap.trace k V (∑ n : N, ρ (x * (n : G))) := (map_sum (LinearMap.trace k V) _ _).symm
    _ = LinearMap.trace k V (ρ x ∘ₗ S) := by rw [hcomp]
    _ = 0 := by rw [hS_zero, LinearMap.comp_zero, map_zero]

/-- In characteristic zero, if `N ◁ G` is a finite normal subgroup not contained in `ρ.ker` for an
irreducible representation `ρ` and every coset element `x * n` (`n ∈ N`) is conjugate in `G` to
`x`, then `ρ.character x = 0`. -/
theorem character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker
    {k : Type*} {G : Type u} {V : Type v} [Field k] [CharZero k] [Group G]
    [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) [ρ.IsIrreducible] (N : Subgroup G) [N.Normal] [Finite N]
    (hN : ¬ N ≤ ρ.ker) {x : G} (hconj : ∀ n ∈ N, IsConj x (x * n)) : ρ.character x = 0 := by
  let _ : Fintype N := Fintype.ofFinite N
  have hsum := ρ.sum_character_mul_normal_eq_zero_of_not_le_ker N hN x
  have hterm (n : N) : ρ.character (x * (n : G)) = ρ.character x := by
    obtain ⟨c, hc⟩ := isConj_iff.mp (hconj (n : G) n.property); exact hc ▸ ρ.char_conj x c
  simp_rw [hterm] at hsum
  rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end Representation

namespace FDRep

/-- Bundled `FDRep` form of `Representation.sum_character_mul_normal_eq_zero_of_not_le_ker`. -/
theorem sum_character_mul_normal_eq_zero_of_not_le_ker
    {k : Type*} {G : Type u} [Field k] [Group G] (W : FDRep k G) [Simple W]
    (N : Subgroup G) [N.Normal] [Fintype N] (hN : ¬ N ≤ W.ρ.ker) (x : G) :
    ∑ n : N, W.character (x * (n : G)) = 0 := by
  have : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  exact Representation.sum_character_mul_normal_eq_zero_of_not_le_ker W.ρ N hN x

/-- Bundled `FDRep` form of
`Representation.character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker`. -/
theorem character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker
    {k : Type*} {G : Type u} [Field k] [CharZero k] [Group G] (W : FDRep k G) [Simple W]
    (N : Subgroup G) [N.Normal] [Finite N] (hN : ¬ N ≤ W.ρ.ker) {x : G}
    (hconj : ∀ n ∈ N, IsConj x (x * n)) : W.character x = 0 := by
  have : Representation.IsIrreducible W.ρ := FDRep.isIrreducible_of_simple W
  exact Representation.character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker W.ρ N hN hconj

end FDRep

end NormalCosetVanishing

/-! ### 3. Canonical Clifford–Determinant Extension Across $p$-Group Quotients -/

section PGroupExtension

private lemma pow_card_eq_one_monoidHom {G M : Type*} [Group G] [CommGroup M]
    (χ : G →* M) : χ ^ Nat.card G = 1 :=
  MonoidHom.ext fun g ↦ by rw [MonoidHom.pow_apply, ← map_pow, pow_card_eq_one', map_one]; rfl

private lemma orderOf_comp_dvd {G H M : Type*} [Group G] [Group H] [CommGroup M]
    (χ : H →* M) (f : G →* H) : orderOf (χ.comp f) ∣ orderOf χ :=
  orderOf_dvd_of_pow_eq_one <| MonoidHom.ext fun g ↦ by
    have h1 : (χ ^ orderOf χ) (f g) = 1 := by rw [pow_orderOf_eq_one]; rfl
    rwa [MonoidHom.pow_apply] at h1

private lemma orderOf_comp_mulEquiv {G H M : Type*} [Group G] [Group H]
    [CommGroup M] (χ : H →* M) (e : G ≃* H) :
    orderOf (χ.comp e.toMonoidHom) = orderOf χ := by
  refine Nat.dvd_antisymm (orderOf_comp_dvd χ e.toMonoidHom) ?_
  have h1 := orderOf_comp_dvd (χ.comp e.toMonoidHom) e.symm.toMonoidHom
  have heq : (χ.comp e.toMonoidHom).comp e.symm.toMonoidHom = χ := by ext; simp
  rwa [heq] at h1

private def linearConjRep {k G V W : Type*} [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (e : V ≃ₗ[k] W) (ρ : Representation k G V) : Representation k G W where
  toFun g := e.conj (ρ g)
  map_one' := by rw [map_one]; exact LinearEquiv.conj_id e
  map_mul' g h := by rw [map_mul]; exact LinearEquiv.conj_comp e _ _

private lemma isIrreducible_of_comp_hom {k : Type*} {G H V : Type*} [Field k] [Group G] [Group H]
    [AddCommGroup V] [Module k V] {σ : Representation k G V} {φ : H →* G}
    (h : Representation.IsIrreducible (σ.comp φ)) : Representation.IsIrreducible σ where
  exists_pair_ne := by
    have := h.nontrivial; obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨⊥, ⊤, fun hbt ↦ hv ?_⟩
    have hv' : v ∈ (⊤ : Subrepresentation σ).toSubmodule := by
      rw [Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
    rwa [← hbt, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv'
  eq_bot_or_eq_top W := by
    let W' : Subrepresentation (σ.comp φ) :=
      ⟨W.toSubmodule, fun x _ hv ↦ W.apply_mem_toSubmodule (φ x) hv⟩
    rcases h.eq_bot_or_eq_top W' with hW | hW
    · exact Or.inl (Subrepresentation.toSubmodule_injective
        (by simpa [W'] using congrArg Subrepresentation.toSubmodule hW))
    · exact Or.inr (Subrepresentation.toSubmodule_injective
        (by simpa [W'] using congrArg Subrepresentation.toSubmodule hW))

private lemma exists_normal_between_index_eq_prime {p : ℕ} (hp : p.Prime)
    {H : Type u} [Group H] [Finite H] {L : Subgroup H} [L.Normal]
    (hquot : IsPGroup p (H ⧸ L)) (hlt : 1 < Nat.card (H ⧸ L)) :
    ∃ M : Subgroup H, L ≤ M ∧ M.Normal ∧ M.index = p ∧
      Nat.card (M ⧸ L.subgroupOf M) < Nat.card (H ⧸ L) ∧ IsPGroup p (M ⧸ L.subgroupOf M) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Group.IsNilpotent (H ⧸ L) := hquot.isNilpotent
  have : Nontrivial (H ⧸ L) := Finite.one_lt_card_iff_nontrivial.mp hlt
  obtain ⟨M_Q, hM_Q_coatom, -⟩ :=
    (eq_top_or_exists_le_coatom (⊥ : Subgroup (H ⧸ L))).resolve_left bot_ne_top
  obtain ⟨hM_Q_norm, hM_Q_idx⟩ := hquot.normal_and_index_eq_prime_of_isCoatom hM_Q_coatom
  let q := QuotientGroup.mk' L
  let M : Subgroup H := M_Q.comap q
  have hLM : L ≤ M := (QuotientGroup.ker_mk' L).symm ▸ MonoidHom.ker_le_comap q M_Q
  have hM_norm : M.Normal := hM_Q_norm.comap q
  have hM_idx : M.index = p :=
    (M_Q.index_comap_of_surjective (QuotientGroup.mk'_surjective L)).trans hM_Q_idx
  have hmul : Nat.card (M ⧸ L.subgroupOf M) * p = Nat.card (H ⧸ L) := by
    rw [← Subgroup.index_eq_card (L.subgroupOf M), ← Subgroup.index_eq_card L, ← hM_idx]
    exact Subgroup.relIndex_mul_index hLM
  have hcard_lt : Nat.card (M ⧸ L.subgroupOf M) < Nat.card (H ⧸ L) :=
    hmul ▸ lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
  let f : M →* H ⧸ L := q.comp M.subtype
  have hf_ker : f.ker = L.subgroupOf M := by ext m; exact QuotientGroup.eq_one_iff (m : H)
  let eQM : M ⧸ L.subgroupOf M ≃* f.range :=
    (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans (QuotientGroup.quotientKerEquivRange f)
  exact ⟨M, hLM, hM_norm, hM_idx, hcard_lt, (hquot.to_subgroup f.range).of_equiv eQM.symm⟩

private lemma exists_extension_of_index_eq_prime_and_inertia_eq_top
    {p : ℕ} (hp : p.Prime) {H : Type u} [Group H] {M : Subgroup H} [M.Normal]
    (hidx : M.index = p) (B₀ : FDRep ℂ M) [Simple B₀] (hT : TauCeti.inertia B₀ = ⊤) :
    ∃ σ₀ : Representation ℂ H B₀, σ₀.comp M.subtype = B₀.ρ := by
  let eTop : TauCeti.inertia B₀ ≃* H := (MulEquiv.subgroupCongr hT).trans Subgroup.topEquiv
  let eQ : (TauCeti.inertia B₀ ⧸ M.subgroupOf (TauCeti.inertia B₀)) ≃* (H ⧸ M) :=
    QuotientGroup.congr (M.subgroupOf (TauCeti.inertia B₀)) M eTop <| by
      ext g; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
      exact ⟨fun ⟨_, hx, hxg⟩ ↦ hxg ▸ hx, fun hg ↦ ⟨⟨g, hT ▸ Subgroup.mem_top g⟩, hg, rfl⟩⟩
  have hcardQ : Nat.card (H ⧸ M) = p := M.index_eq_card.symm.trans hidx
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (H ⧸ M) := Nat.finite_of_card_ne_zero (hcardQ ▸ hp.ne_zero)
  have : IsCyclic (H ⧸ M) := isCyclic_of_prime_card hcardQ
  have : Finite (TauCeti.inertia B₀ ⧸ M.subgroupOf (TauCeti.inertia B₀)) :=
    Finite.of_equiv _ eQ.symm.toEquiv
  have : IsCyclic (TauCeti.inertia B₀ ⧸ M.subgroupOf (TauCeti.inertia B₀)) :=
    isCyclic_of_surjective eQ.symm eQ.symm.surjective
  obtain ⟨σI, hσI⟩ := TauCeti.exists_extension_of_simple_of_isCyclic_quotient B₀
  refine ⟨σI.comp eTop.symm.toMonoidHom, MonoidHom.ext fun m ↦ LinearMap.ext fun x ↦ ?_⟩
  have hsub : eTop.symm (m : H) = Subgroup.inclusion (TauCeti.le_inertia B₀) m := Subtype.ext rfl
  change σI (eTop.symm (m : H)) x = B₀.ρ m x
  rw [hsub]; exact LinearMap.congr_fun (DFunLike.congr_fun hσI m) x

private lemma eq_charTwist_of_comp_eq_of_simple
    {H : Type u} [Group H] {M : Subgroup H} [M.Normal]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {τ : Representation ℂ M V} (hτ : τ.IsIrreducible)
    {σ₁ σ₂ : Representation ℂ H V}
    (h₁ : σ₁.comp M.subtype = τ) (h₂ : σ₂.comp M.subtype = τ) :
    ∃ c : H →* ℂˣ, M ≤ c.ker ∧ σ₂ = σ₁.charTwist c := by
  let B₀ : FDRep ℂ M := FDRep.of τ
  have : Simple B₀ := (FDRep.simple_iff_isIrreducible B₀).mpr hτ
  have : Nontrivial V := hτ.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hscalar (h : H) : ∃ u : ℂˣ, σ₂ h = (u : ℂ) • σ₁ h := by
    let φ_lin : V →ₗ[ℂ] V := σ₁ h⁻¹ ∘ₗ σ₂ h
    have hcomm (m : M) : φ_lin ∘ₗ τ m = τ m ∘ₗ φ_lin := by
      let m' : M := ⟨h * (m : H) * h⁻¹, Subgroup.Normal.conj_mem (m : H) m.property h⟩
      have hm₁ : σ₁ (m : H) = τ m := DFunLike.congr_fun h₁ m
      have hm₂ : σ₂ (m : H) = τ m := DFunLike.congr_fun h₂ m
      have hm'₁ : σ₁ (m' : H) = τ m' := DFunLike.congr_fun h₁ m'
      have hm'₂ : σ₂ (m' : H) = τ m' := DFunLike.congr_fun h₂ m'
      have hconj₁ : h * (m : H) = (m' : H) * h := by simp [m', mul_assoc]
      have hconj₂ : h⁻¹ * (m' : H) = (m : H) * h⁻¹ := by simp [m', mul_assoc]
      calc
        (σ₁ h⁻¹ ∘ₗ σ₂ h) ∘ₗ τ m = σ₁ h⁻¹ ∘ₗ σ₂ (h * (m : H)) := by
          rw [← hm₂, LinearMap.comp_assoc, map_mul, Module.End.mul_eq_comp]
        _ = (σ₁ h⁻¹ ∘ₗ σ₁ (m' : H)) ∘ₗ σ₂ h := by
          rw [hconj₁, map_mul, Module.End.mul_eq_comp, hm'₂, ← hm'₁, LinearMap.comp_assoc]
        _ = τ m ∘ₗ (σ₁ h⁻¹ ∘ₗ σ₂ h) := by
          rw [← Module.End.mul_eq_comp (f := σ₁ h⁻¹), ← map_mul, hconj₂, map_mul,
            Module.End.mul_eq_comp, hm₁, LinearMap.comp_assoc]
    let f_hom : B₀ ⟶ B₀ :=
      { hom := FGModuleCat.ofHom φ_lin
        comm m := FGModuleCat.hom_ext <| by
          change φ_lin ∘ₗ B₀.ρ m = B₀.ρ m ∘ₗ φ_lin; exact hcomm m }
    obtain ⟨c, hc⟩ := CategoryTheory.endomorphism_simple_eq_smul_id ℂ f_hom
    have hφ_eq : φ_lin = c • LinearMap.id :=
      LinearMap.ext fun v ↦ congrArg (fun g : B₀ ⟶ B₀ ↦ g.hom.hom.hom v) hc.symm
    have hσ₂_eq : σ₂ h = c • σ₁ h := by
      calc
        σ₂ h = (σ₁ h ∘ₗ σ₁ h⁻¹) ∘ₗ σ₂ h := by
          rw [← Module.End.mul_eq_comp (f := σ₁ h), ← map_mul, mul_inv_cancel, map_one,
            Module.End.one_eq_id, LinearMap.id_comp]
        _ = σ₁ h ∘ₗ φ_lin := LinearMap.comp_assoc _ _ _
        _ = c • σ₁ h := by rw [hφ_eq, LinearMap.comp_smul, LinearMap.comp_id]
    have hc_ne : c ≠ 0 := fun hc0 ↦ hv₀ <| by
      rw [hc0, zero_smul] at hσ₂_eq
      calc
        v₀ = (σ₂ h⁻¹ * σ₂ h) v₀ := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
        _ = 0 := by change σ₂ h⁻¹ (σ₂ h v₀) = 0; rw [hσ₂_eq, LinearMap.zero_apply, map_zero]
    exact ⟨Units.mk0 c hc_ne, hσ₂_eq⟩
  have huniq (h : H) {u₁ u₂ : ℂˣ} (hu₁ : (u₁ : ℂ) • σ₁ h = (u₂ : ℂ) • σ₁ h) : u₁ = u₂ := by
    have hinv : σ₁ h v₀ ≠ 0 := fun hz ↦ hv₀ <| by
      calc
        v₀ = (σ₁ h⁻¹ * σ₁ h) v₀ := by rw [← map_mul, inv_mul_cancel, map_one]; rfl
        _ = 0 := by change σ₁ h⁻¹ (σ₁ h v₀) = 0; rw [hz, map_zero]
    exact Units.ext (smul_left_injective ℂ hinv (LinearMap.congr_fun hu₁ v₀))
  let c_fun : H → ℂˣ := fun h ↦ Classical.choose (hscalar h)
  have hc_spec (h : H) : σ₂ h = (c_fun h : ℂ) • σ₁ h := Classical.choose_spec (hscalar h)
  let c : H →* ℂˣ :=
    { toFun := c_fun
      map_one' := huniq 1 <| by rw [← hc_spec 1, map_one, map_one, Units.val_one, one_smul]
      map_mul' g h := huniq (g * h) <| by
        rw [← hc_spec (g * h), map_mul, hc_spec g, hc_spec h, map_mul]
        ext v; simp [Module.End.mul_eq_comp, smul_smul, mul_comm] }
  refine ⟨c, fun m hm ↦ MonoidHom.mem_ker.mpr (huniq m ?_), ?_⟩
  · have hm₁ : σ₁ m = τ ⟨m, hm⟩ := DFunLike.congr_fun h₁ ⟨m, hm⟩
    have hm₂ : σ₂ m = τ ⟨m, hm⟩ := DFunLike.congr_fun h₂ ⟨m, hm⟩
    change (c_fun m : ℂ) • σ₁ m = ((1 : ℂˣ) : ℂ) • σ₁ m
    rw [← hc_spec m, Units.val_one, one_smul, hm₁, hm₂]
  · ext h v; rw [Representation.charTwist_apply, hc_spec h]; rfl

private lemma pgroup_extension_aux {p : ℕ} (hp : p.Prime) :
    ∀ (n : ℕ) {H : Type u} [Group H] [Finite H] (L : Subgroup H) [L.Normal],
      Nat.card (H ⧸ L) = n → IsPGroup p (H ⧸ L) →
      ∀ (A : FDRep ℂ L) [Simple A],
        TauCeti.inertia A = ⊤ → ¬ p ∣ Module.finrank ℂ A → ¬ p ∣ orderOf A.detChar →
        ∃! σ : Representation ℂ H A,
          σ.comp L.subtype = A.ρ ∧ ¬ p ∣ orderOf σ.detChar := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H _ _ L _ hn hquot A _ hI hdeg hdet
    rcases le_or_gt n 1 with hn1 | hn_gt
    · have hL_top : L = ⊤ := Subgroup.index_eq_one.mp
        (L.index_eq_card.trans (hn.trans (le_antisymm hn1 (hn ▸ Nat.card_pos))))
      let eTop : L ≃* H := (MulEquiv.subgroupCongr hL_top).trans Subgroup.topEquiv
      let σ : Representation ℂ H A := A.ρ.comp eTop.symm.toMonoidHom
      have hcomp : σ.comp L.subtype = A.ρ := MonoidHom.ext fun l ↦ LinearMap.ext fun x ↦ by
        have he : eTop.symm (l : H) = l := Subtype.ext rfl
        change A.ρ (eTop.symm (l : H)) x = A.ρ l x; rw [he]
      have hord : orderOf σ.detChar = orderOf A.detChar := by
        rw [show σ.detChar = (Representation.detChar A.ρ).comp eTop.symm.toMonoidHom from
          Representation.detChar_comp A.ρ eTop.symm.toMonoidHom]
        exact orderOf_comp_mulEquiv A.detChar eTop.symm
      refine ⟨σ, ⟨hcomp, hord ▸ hdet⟩, fun σ' ⟨hcomp', _⟩ ↦ MonoidHom.ext fun h ↦
        LinearMap.ext fun x ↦ ?_⟩
      let l : L := ⟨h, hL_top ▸ Subgroup.mem_top h⟩
      exact (LinearMap.congr_fun (DFunLike.congr_fun hcomp' l) x).trans
        (LinearMap.congr_fun (DFunLike.congr_fun hcomp l) x).symm
    · obtain ⟨M, hLM, hM_norm, hM_idx, hcard_lt, hQM_p⟩ :=
        exists_normal_between_index_eq_prime hp hquot (hn ▸ hn_gt)
      let L_M : Subgroup M := L.subgroupOf M
      let eL : L_M ≃* L := L.subgroupOfEquivOfLe hLM
      let A_M : FDRep ℂ L_M := (Action.res (FGModuleCat ℂ) eL.toMonoidHom).obj A
      have hA_M_irr : Representation.IsIrreducible A_M.ρ :=
        (MonoidHom.isIrreducible_comp_surjective_iff eL.toMonoidHom eL.surjective A.ρ).mpr
          (FDRep.isIrreducible_of_simple A)
      let _ : Simple A_M := (FDRep.simple_iff_isIrreducible A_M).mpr hA_M_irr
      have hI_M : TauCeti.inertia A_M = ⊤ := by
        rw [eq_top_iff]; intro m _
        obtain ⟨a, ha⟩ := TauCeti.mem_inertia_iff_exists_linearEquiv.mp
          (hI ▸ Subgroup.mem_top (m : H))
        refine TauCeti.mem_inertia_iff_exists_linearEquiv.mpr ⟨a, fun l x ↦ ?_⟩
        exact (ha (eL l) x).trans (congrArg (fun u ↦ A.ρ u (a x)) (Subtype.ext rfl))
      have hdet_M : ¬ p ∣ orderOf A_M.detChar := by
        rw [FDRep.detChar_actionRes, orderOf_comp_mulEquiv A.detChar eL]; exact hdet
      obtain ⟨τ, ⟨hτ_comp, hτ_det⟩, hτ_uniq⟩ :=
        ih (Nat.card (M ⧸ L_M)) (hn ▸ hcard_lt) L_M rfl hQM_p A_M hI_M hdeg hdet_M
      have hτ_irr : τ.IsIrreducible := isIrreducible_of_comp_hom (hτ_comp.symm ▸ hA_M_irr)
      let B₀ : FDRep ℂ M := FDRep.of τ
      let _ : Simple B₀ := (FDRep.simple_iff_isIrreducible B₀).mpr hτ_irr
      have hI_B₀ : TauCeti.inertia B₀ = ⊤ := by
        rw [eq_top_iff]; intro h _
        obtain ⟨a, ha⟩ := TauCeti.mem_inertia_iff_exists_linearEquiv.mp (hI ▸ Subgroup.mem_top h)
        let aM : A_M ≃ₗ[ℂ] A_M := a
        let τ' : Representation ℂ M A_M :=
          linearConjRep aM.symm (τ.comp (MulAut.conjNormal h).toMonoidHom)
        have hτ'_comp : τ'.comp L_M.subtype = A_M.ρ :=
          MonoidHom.ext fun l ↦ LinearMap.ext fun x ↦ by
            let l' : L_M := ⟨MulAut.conjNormal h (l : M),
              Subgroup.mem_subgroupOf.mpr (Subgroup.Normal.conj_mem (l : H) l.property h)⟩
            have hconj_l : eL l' = MulAut.conjNormal h (eL l) := Subtype.ext rfl
            have hτ_l' : τ (l' : M) (aM x) = A_M.ρ l' (aM x) :=
              LinearMap.congr_fun (DFunLike.congr_fun hτ_comp l') (aM x)
            change aM.symm (τ (l' : M) (aM x)) = A_M.ρ l x
            rw [hτ_l']
            change a.symm (A.ρ (eL l') (a x)) = A.ρ (eL l) x
            rw [hconj_l, ← ha (eL l) x, a.symm_apply_apply]
        have hτ'_det_eq : τ'.detChar = τ.detChar.comp (MulAut.conjNormal h).toMonoidHom :=
          MonoidHom.ext fun m ↦ Units.ext <| by
            rw [Representation.coe_detChar_apply, MonoidHom.comp_apply,
              Representation.coe_detChar_apply]
            exact LinearMap.det_conj (τ (MulAut.conjNormal h m)) aM.symm
        have hτ'_det : ¬ p ∣ orderOf τ'.detChar := by
          rw [hτ'_det_eq, orderOf_comp_mulEquiv τ.detChar (MulAut.conjNormal h)]; exact hτ_det
        have hτ'_eq : τ' = τ := hτ_uniq τ' ⟨hτ'_comp, hτ'_det⟩
        refine TauCeti.mem_inertia_iff_exists_linearEquiv.mpr ⟨aM, fun m x ↦ ?_⟩
        have heval : aM.symm (τ (MulAut.conjNormal h m) (aM x)) = τ m x :=
          LinearMap.congr_fun (DFunLike.congr_fun hτ'_eq m) x
        have happly := congrArg aM heval.symm
        rwa [aM.apply_symm_apply] at happly
      obtain ⟨σ₀, hσ₀_comp⟩ :=
        exists_extension_of_index_eq_prime_and_inertia_eq_top hp hM_idx B₀ hI_B₀
      let d : ℕ := Module.finrank ℂ A_M
      let r : ℕ := orderOf τ.detChar
      have hM_ker : M ≤ (σ₀.detChar ^ r).ker := fun m hm ↦ by
        rw [MonoidHom.mem_ker, MonoidHom.pow_apply]
        have hm_det : σ₀.detChar m = τ.detChar ⟨m, hm⟩ := Units.ext <| by
          rw [Representation.coe_detChar_apply, Representation.coe_detChar_apply]
          exact congrArg LinearMap.det (DFunLike.congr_fun hσ₀_comp ⟨m, hm⟩)
        have hpow_m : (τ.detChar ^ r) ⟨m, hm⟩ = 1 := by rw [pow_orderOf_eq_one]; rfl
        rw [hm_det]; rwa [MonoidHom.pow_apply] at hpow_m
      let ν : H ⧸ M →* ℂˣ := QuotientGroup.lift M (σ₀.detChar ^ r) hM_ker
      have hcardQM : Nat.card (H ⧸ M) = p := M.index_eq_card.symm.trans hM_idx
      have hν_pow : ν ^ p = 1 := hcardQM ▸ pow_card_eq_one_monoidHom ν
      have hcop : Nat.Coprime (d * r) p :=
        (hp.coprime_iff_not_dvd.mpr (hp.not_dvd_mul hdeg hτ_det)).symm
      let k : ℤ := Int.gcdA (d * r : ℤ) p
      let b : ℤ := Int.gcdB (d * r : ℤ) p
      have hbez : (1 : ℤ) = (d * r : ℤ) * k + (p : ℤ) * b := by
        have hgcd : Int.gcd (d * r : ℤ) p = 1 := hcop
        simpa [hgcd] using Int.gcd_eq_gcd_ab (d * r : ℤ) p
      have hν_pb : ν ^ ((p : ℤ) * b) = 1 := by rw [zpow_mul, zpow_natCast, hν_pow, one_zpow]
      let χ : H →* ℂˣ := ((ν⁻¹) ^ k).comp (QuotientGroup.mk' M)
      let σ : Representation ℂ H A_M := σ₀.charTwist χ
      have hσ_M : σ.comp M.subtype = τ := MonoidHom.ext fun m ↦ LinearMap.ext fun x ↦ by
        have hmk : QuotientGroup.mk' M (m : H) = 1 :=
            (QuotientGroup.eq_one_iff (m : H)).mpr m.property
        change (σ₀.charTwist χ (m : H)) x = τ m x; rw [Representation.charTwist_apply]
        change ((ν⁻¹ ^ k) (QuotientGroup.mk' M (m : H)) : ℂ) • σ₀ (m : H) x = τ m x
        rw [hmk, map_one, Units.val_one, one_smul]
        exact LinearMap.congr_fun (DFunLike.congr_fun hσ₀_comp m) x
      have hσ_L : σ.comp L.subtype = A.ρ := MonoidHom.ext fun l ↦ LinearMap.ext fun x ↦ by
        let lM : L_M := ⟨⟨(l : H), hLM l.property⟩, l.property⟩
        exact (LinearMap.congr_fun (DFunLike.congr_fun hσ_M lM.val) x).trans
          (LinearMap.congr_fun (DFunLike.congr_fun hτ_comp lM) x)
      have hσ_det_pow : σ.detChar ^ r = 1 := MonoidHom.ext fun h ↦ by
        rw [show σ.detChar = χ ^ d * σ₀.detChar from Representation.detChar_charTwist χ σ₀,
          mul_pow, ← pow_mul, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.one_apply]
        let qh : H ⧸ M := QuotientGroup.mk' M h
        change (χ h) ^ (d * r) * ν qh = 1
        have hχ_pow : (χ h) ^ (d * r) = (ν qh)⁻¹ := by
          change (((ν qh)⁻¹) ^ k) ^ (d * r) = (ν qh)⁻¹
          rw [← zpow_natCast, ← zpow_mul, mul_comm k, Nat.cast_mul]
          have hν_qh_pb : (ν qh) ^ ((p : ℤ) * b) = 1 := by simpa using DFunLike.congr_fun hν_pb qh
          calc
            ((ν qh)⁻¹) ^ ((d * r : ℤ) * k) = ((ν qh) ^ ((d * r : ℤ) * k))⁻¹ := inv_zpow (ν qh) _
            _ = ((ν qh) ^ ((d * r : ℤ) * k + (p : ℤ) * b))⁻¹ := by
              rw [zpow_add, hν_qh_pb, mul_one]
            _ = (ν qh)⁻¹ := by rw [← hbez, zpow_one]
        rw [hχ_pow, inv_mul_cancel]
      have hσ_det : ¬ p ∣ orderOf σ.detChar :=
        fun hdvd ↦ hτ_det (hdvd.trans (orderOf_dvd_of_pow_eq_one hσ_det_pow))
      refine ⟨σ, ⟨hσ_L, hσ_det⟩, fun σ' ⟨hσ'_L, hσ'_det⟩ ↦ ?_⟩
      let σ'M : Representation ℂ H A_M := σ'
      let τ' : Representation ℂ M A_M := σ'M.comp M.subtype
      have hτ'_L : τ'.comp L_M.subtype = A_M.ρ :=
        MonoidHom.ext fun l ↦ LinearMap.ext fun x ↦
          LinearMap.congr_fun (DFunLike.congr_fun hσ'_L (eL l)) x
      have hτ'_det : ¬ p ∣ orderOf τ'.detChar := by
        rw [Representation.detChar_comp]
        exact fun hdvd ↦ hσ'_det (hdvd.trans (orderOf_comp_dvd σ'.detChar M.subtype))
      obtain ⟨c, hc_ker, hσ'_twist⟩ :=
        eq_charTwist_of_comp_eq_of_simple hτ_irr hσ_M (hτ_uniq τ' ⟨hτ'_L, hτ'_det⟩)
      let cQ : H ⧸ M →* ℂˣ := QuotientGroup.lift M c hc_ker
      have hc_pow_p : c ^ p = 1 := MonoidHom.ext fun h ↦ by
        change (cQ ^ p) (QuotientGroup.mk' M h) = 1
        rw [← hcardQM, pow_card_eq_one_monoidHom cQ]; rfl
      let r₁ : ℕ := orderOf σ.detChar
      let r₂ : ℕ := orderOf σ'M.detChar
      have hc_pow_dr : c ^ (d * (r₁ * r₂)) = 1 := by
        have hdet_tw : σ'M.detChar = c ^ d * σ.detChar := by
          rw [hσ'_twist]; exact Representation.detChar_charTwist c σ
        have hpow_eq := congrArg (· ^ (r₁ * r₂)) hdet_tw
        have hlhs : σ'M.detChar ^ (r₁ * r₂) = 1 := by
          rw [mul_comm r₁ r₂, pow_mul, pow_orderOf_eq_one, one_pow]
        have hrhs : (c ^ d * σ.detChar) ^ (r₁ * r₂) = c ^ (d * (r₁ * r₂)) := by
          rw [mul_pow, ← pow_mul, pow_mul σ.detChar r₁ r₂, pow_orderOf_eq_one, one_pow, mul_one]
        rw [hlhs, hrhs] at hpow_eq; exact hpow_eq.symm
      have hcop_c : Nat.Coprime p (d * (r₁ * r₂)) :=
        hp.coprime_iff_not_dvd.mpr (hp.not_dvd_mul hdeg (hp.not_dvd_mul hσ_det hσ'_det))
      have hord_c : orderOf c ∣ 1 := hcop_c.gcd_eq_one ▸ Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one hc_pow_p) (orderOf_dvd_of_pow_eq_one hc_pow_dr)
      have hc_one : c = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_c)
      exact hσ'_twist.trans (MonoidHom.ext fun h ↦ LinearMap.ext fun x ↦ by
        rw [Representation.charTwist_apply, hc_one, MonoidHom.one_apply, Units.val_one, one_smul])

/-- **Canonical Clifford–determinant extension across $p$-group quotients** (carrier-preserving
existence and uniqueness). Let `H` be a finite group, `p` a prime, `L ◁ H` a normal subgroup such
that `H ⧸ L` is a `p`-group, and `A : FDRep ℂ L` a simple representation with `inertia A = ⊤`,
`¬ p ∣ Module.finrank ℂ A`, and `¬ p ∣ orderOf A.detChar`. Then there exists a **unique**
representation `σ : Representation ℂ H A` on the underlying vector space of `A` satisfying
`σ.comp L.subtype = A.ρ` and `¬ p ∣ orderOf σ.detChar`. -/
theorem Representation.existsUnique_extension_of_isPGroup_quotient
    {p : ℕ} (hp : p.Prime) {H : Type u} [Group H] [Finite H] {L : Subgroup H} [L.Normal]
    (hquot : IsPGroup p (H ⧸ L)) (A : FDRep ℂ L) [Simple A]
    (hI : TauCeti.inertia A = ⊤) (hdeg : ¬ p ∣ Module.finrank ℂ A)
    (hdet : ¬ p ∣ orderOf A.detChar) :
    ∃! σ : Representation ℂ H A, σ.comp L.subtype = A.ρ ∧ ¬ p ∣ orderOf σ.detChar :=
  pgroup_extension_aux hp (Nat.card (H ⧸ L)) L rfl hquot A hI hdeg hdet

namespace FDRep

/-- **Bundled canonical Clifford–determinant extension across $p$-group quotients.** Under the
hypotheses of `Representation.existsUnique_extension_of_isPGroup_quotient`, `A` extends to a simple
object `B : FDRep ℂ H` satisfying `Nonempty (L.resFDRep B ≅ A)` and `¬ p ∣ orderOf B.detChar`. -/
theorem exists_simple_extension_of_isPGroup_quotient
    {p : ℕ} (hp : p.Prime) {H : Type u} [Group H] [Finite H] {L : Subgroup H} [L.Normal]
    (hquot : IsPGroup p (H ⧸ L)) (A : FDRep ℂ L) [Simple A]
    (hI : TauCeti.inertia A = ⊤) (hdeg : ¬ p ∣ Module.finrank ℂ A)
    (hdet : ¬ p ∣ orderOf A.detChar) :
    ∃ B : FDRep ℂ H, Simple B ∧ Nonempty (L.resFDRep B ≅ A) ∧ ¬ p ∣ orderOf B.detChar := by
  obtain ⟨σ, ⟨hσ_comp, hσ_det⟩, -⟩ :=
    Representation.existsUnique_extension_of_isPGroup_quotient hp hquot A hI hdeg hdet
  have hσ_irr : σ.IsIrreducible :=
    isIrreducible_of_comp_hom (hσ_comp.symm ▸ FDRep.isIrreducible_of_simple A)
  exact ⟨FDRep.of σ, (FDRep.simple_iff_isIrreducible (FDRep.of σ)).mpr hσ_irr,
    TauCeti.nonempty_fdRepIso_iff.mpr ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun l ↦
      LinearMap.ext fun x ↦ LinearMap.congr_fun (DFunLike.congr_fun hσ_comp l) x⟩,
    hσ_det⟩

/-- **Uniqueness up to isomorphism of canonical Clifford–determinant extensions.** If
`B₁, B₂ : FDRep ℂ H` both restrict on `L ◁ H` to a simple `A : FDRep ℂ L` (`¬ p ∣ finrank ℂ A`)
across a finite $p$-group quotient `H ⧸ L` and both satisfy `¬ p ∣ orderOf Bᵢ.detChar`, then
`Nonempty (B₁ ≅ B₂)`. -/
theorem nonempty_iso_of_extension_of_isPGroup_quotient
    {p : ℕ} (hp : p.Prime) {H : Type u} [Group H] [Finite H] {L : Subgroup H} [L.Normal]
    (hquot : IsPGroup p (H ⧸ L)) {A : FDRep ℂ L} [Simple A]
    (hdeg : ¬ p ∣ Module.finrank ℂ A)
    {B₁ B₂ : FDRep ℂ H} (hExt₁ : Nonempty (L.resFDRep B₁ ≅ A))
    (hExt₂ : Nonempty (L.resFDRep B₂ ≅ A))
    (hdet₁ : ¬ p ∣ orderOf B₁.detChar) (hdet₂ : ¬ p ∣ orderOf B₂.detChar) :
    Nonempty (B₁ ≅ B₂) := by
  have hI : TauCeti.inertia A = ⊤ := by
    obtain ⟨i₁⟩ := hExt₁; rw [← TauCeti.inertia_congr i₁, FDRep.inertia_resFDRep]
  have hdetA : ¬ p ∣ orderOf A.detChar := by
    obtain ⟨i₁⟩ := hExt₁; rw [← FDRep.detChar_eq_of_iso i₁, FDRep.detChar_actionRes]
    exact fun hdvd ↦ hdet₁ (hdvd.trans (orderOf_comp_dvd B₁.detChar L.subtype))
  obtain ⟨e₁⟩ := TauCeti.nonempty_fdRepIso_iff.mp hExt₁
  obtain ⟨e₂⟩ := TauCeti.nonempty_fdRepIso_iff.mp hExt₂
  let f₁ : B₁ ≃ₗ[ℂ] A := e₁.toLinearEquiv
  let f₂ : B₂ ≃ₗ[ℂ] A := e₂.toLinearEquiv
  let σ₁ : Representation ℂ H A := linearConjRep f₁ B₁.ρ
  let σ₂ : Representation ℂ H A := linearConjRep f₂ B₂.ρ
  have hσ₁_comp : σ₁.comp L.subtype = A.ρ := MonoidHom.ext fun l ↦ LinearMap.ext fun x ↦ by
    have h1 : f₁ (B₁.ρ (l : H) (f₁.symm x)) = A.ρ l (f₁ (f₁.symm x)) :=
      LinearMap.congr_fun (e₁.toIntertwiningMap.isIntertwining' l) (f₁.symm x)
    exact h1.trans (congrArg (A.ρ l) (f₁.apply_symm_apply x))
  have hσ₂_comp : σ₂.comp L.subtype = A.ρ := MonoidHom.ext fun l ↦ LinearMap.ext fun x ↦ by
    have h2 : f₂ (B₂.ρ (l : H) (f₂.symm x)) = A.ρ l (f₂ (f₂.symm x)) :=
      LinearMap.congr_fun (e₂.toIntertwiningMap.isIntertwining' l) (f₂.symm x)
    exact h2.trans (congrArg (A.ρ l) (f₂.apply_symm_apply x))
  have hσ₁_det : σ₁.detChar = B₁.detChar := MonoidHom.ext fun h ↦ Units.ext <| by
    rw [Representation.coe_detChar_apply, FDRep.detChar_def, Representation.coe_detChar_apply]
    exact LinearMap.det_conj (B₁.ρ h) f₁
  have hσ₂_det : σ₂.detChar = B₂.detChar := MonoidHom.ext fun h ↦ Units.ext <| by
    rw [Representation.coe_detChar_apply, FDRep.detChar_def, Representation.coe_detChar_apply]
    exact LinearMap.det_conj (B₂.ρ h) f₂
  obtain ⟨_, _, huniq⟩ :=
    Representation.existsUnique_extension_of_isPGroup_quotient hp hquot A hI hdeg hdetA
  have heq : σ₁ = σ₂ :=
    (huniq σ₁ ⟨hσ₁_comp, hσ₁_det ▸ hdet₁⟩).trans (huniq σ₂ ⟨hσ₂_comp, hσ₂_det ▸ hdet₂⟩).symm
  refine TauCeti.nonempty_fdRepIso_iff.mpr
    ⟨Representation.Equiv.mk (f₁.trans f₂.symm) fun h ↦ LinearMap.ext fun v ↦ ?_⟩
  have hv : f₁ (B₁.ρ h (f₁.symm (f₁ v))) = f₂ (B₂.ρ h (f₂.symm (f₁ v))) :=
    LinearMap.congr_fun (DFunLike.congr_fun heq h) (f₁ v)
  rw [f₁.symm_apply_apply] at hv
  change f₂.symm (f₁ (B₁.ρ h v)) = B₂.ρ h (f₂.symm (f₁ v))
  rw [hv, f₂.symm_apply_apply]

end FDRep

end PGroupExtension

/-! ### 4. Concrete Character-Vanishing Witness on `Equiv.Perm (Fin 3)` -/

section PermFinThreeWitness

private lemma not_isMulCommutative_perm_fin_three :
    ¬ IsMulCommutative (Equiv.Perm (Fin 3)) := fun _ ↦ by
  have hcomm : (Equiv.swap (0 : Fin 3) 1) * Equiv.swap 1 2 =
      (Equiv.swap 1 2) * Equiv.swap 0 1 := mul_comm' _ _
  revert hcomm; decide

private lemma characterDegree_eq_two_of_one_lt_perm_fin_three
    {i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3))))}
    (hi : 1 < TauCeti.characterDegree ℂ i) : TauCeti.characterDegree ℂ i = 2 := by
  classical
  let G := Equiv.Perm (Fin 3)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hcardG : Nat.card G = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  let L₁ := TauCeti.linearDegreeRows ℂ G
  have hcard_L₁ : L₁.card = 2 := by
    rw [TauCeti.card_linearDegreeRows_eq_card_abelianization,
      TauCeti.card_abelianization_perm_fin_three]
  have hi_notMem : i ∉ L₁ := by rw [TauCeti.mem_linearDegreeRows_iff]; omega
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun j ↦ TauCeti.characterDegree ℂ j ^ 2)
    (Finset.subset_univ (Insert.insert i L₁))
  rw [Finset.sum_insert hi_notMem, TauCeti.sum_characterDegree_sq_eq_card, hcardG] at hsum_le
  have hsum_L₁ : ∑ j ∈ L₁, TauCeti.characterDegree ℂ j ^ 2 = 2 :=
    (Finset.sum_congr rfl fun j hj ↦ by
      rw [TauCeti.mem_linearDegreeRows_iff.mp hj, one_pow]).trans (by simp [hcard_L₁])
  rw [hsum_L₁] at hsum_le; nlinarith

private lemma exists_characterDegree_eq_two_perm_fin_three :
    ∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
      TauCeti.characterDegree ℂ i = 2 := by
  let G := Equiv.Perm (Fin 3)
  let _ : Invertible (Nat.card G : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hnot_all : ¬ ∀ i : Fin (Nat.card (ConjClasses G)), TauCeti.characterDegree ℂ i = 1 :=
    fun hall ↦ not_isMulCommutative_perm_fin_three
      (TauCeti.isMulCommutative_iff_forall_characterDegree_eq_one.mpr hall)
  push Not at hnot_all; obtain ⟨i, hi_ne⟩ := hnot_all
  exact ⟨i, characterDegree_eq_two_of_one_lt_perm_fin_three
    (lt_of_le_of_ne (TauCeti.characterDegree_pos ℂ i) (Ne.symm hi_ne))⟩

/-- **Prime-power character-vanishing witness on `Equiv.Perm (Fin 3)`**: the unique degree-`2`
complex irreducible character of `S₃` vanishes at the `2`-element `Equiv.swap 0 1` (since every
coset element in `(Equiv.swap 0 1) A₃` is conjugate to `Equiv.swap 0 1` and `A₃` is not in the
kernel), witnessing both `Representation.character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker`
and `Group.dvd_characterDegree_of_isPrimePowerElement_of_irreducibleCharacter_eq_zero`. -/
theorem Group.exists_irreducibleCharacter_swap_eq_zero_perm_fin_three :
    ∃ i : Fin (Nat.card (ConjClasses (Equiv.Perm (Fin 3)))),
      TauCeti.characterDegree ℂ i = 2 ∧
      Group.IsPrimePowerElement 2 (Equiv.swap (0 : Fin 3) 1) ∧
      TauCeti.irreducibleCharacter ℂ i (Equiv.swap 0 1) = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_characterDegree_eq_two_perm_fin_three
  have hpow : Group.IsPrimePowerElement 2 (Equiv.swap (0 : Fin 3) 1) :=
    ⟨Nat.prime_two, 1, by rw [pow_one]; exact Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩⟩
  let A₃ := alternatingGroup (Fin 3)
  have hnot_ker : ¬ A₃ ≤ (TauCeti.irreducibleRepresentation ℂ i₀).ker := fun hle ↦ by
    have : Representation.IsTrivial ((TauCeti.irreducibleRepresentation ℂ i₀).comp A₃.subtype) :=
      ⟨fun n ↦ hle n.property⟩
    let ρQ := (TauCeti.irreducibleRepresentation ℂ i₀).ofQuotient A₃
    have : ρQ.IsIrreducible :=
      ((TauCeti.irreducibleRepresentation ℂ i₀).isIrreducible_ofQuotient_iff A₃).mpr inferInstance
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : IsCyclic (Equiv.Perm (Fin 3) ⧸ A₃) :=
      isCyclic_of_prime_card alternatingGroup.index_eq_two
    have : IsMulCommutative (Equiv.Perm (Fin 3) ⧸ A₃) := inferInstance
    have hdvd1 :
        TauCeti.characterDegree ℂ i₀ ∣ (⊤ : Subgroup (Equiv.Perm (Fin 3) ⧸ A₃)).index := by
      simpa [ρQ] using ρQ.finrank_dvd_index_of_normal_of_isMulCommutative ⊤
    rw [Subgroup.index_top, hi₀] at hdvd1; omega
  have hconj : ∀ n ∈ A₃, IsConj (Equiv.swap (0 : Fin 3) 1) (Equiv.swap 0 1 * n) := fun n hn ↦ by
    rw [Equiv.Perm.mem_alternatingGroup] at hn; rw [isConj_iff]; revert hn n; decide
  have hzero : TauCeti.irreducibleCharacter ℂ i₀ (Equiv.swap 0 1) = 0 := by
    rw [← TauCeti.character_irreducibleRepresentation]
    exact (TauCeti.irreducibleRepresentation ℂ i₀
      |>.character_eq_zero_of_forall_mem_isConj_mul_of_not_le_ker A₃ hnot_ker hconj)
  exact ⟨i₀, hi₀, hpow, hzero⟩

end PermFinThreeWitness

end
