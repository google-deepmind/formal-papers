module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.Additive.FreimanHom

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ruzsa's Finite-Torsion Modeling Lemma and Integer Linear Projections

This module proves Ruzsa's modeling lemma (`Finset.exists_isAddFreimanIso_zmod`) together with
the supporting lattice-projection infrastructure on finitely generated torsion-free abelian groups
and sharpness witnesses:

1. **Basis and injective integer linear projections on finitely generated closures**: for any
   torsion-free abelian group `G` (`[AddCommGroup G] [IsAddTorsionFree G]`) and finite generating
   set `A : Finset G`, the subgroup `H := AddSubgroup.closure (A : Set G)` is a finitely generated
   torsion-free `ℤ`-module, hence isomorphic to `Fin r → ℤ` for some `r : ℕ`
   (`AddCommGroup.exists_addEquiv_fin_int_closure`). Choosing a sufficiently large base `M` yields
   an additive homomorphism `φ : H →+ ℤ` injective on any prescribed finite subset `T : Finset H`
   (`AddCommGroup.exists_addMonoidHom_int_injOn_closure`).
2. **Ruzsa's finite-torsion modeling lemma (`Finset.exists_isAddFreimanIso_zmod`)**: for every
   nonempty finite subset `A` of a torsion-free abelian group `G`, integer `s ≥ 1`, and modulus
   `N` satisfying `2 * #(s • A - s • A) ≤ N + 1`, there exist a subset `A' ⊆ A` with
   `#A ≤ s * #A'` and a map `φ : G → ZMod N` inducing an additive Freiman `s`-isomorphism from
   `A'` onto `A'.image φ`.
3. **Non-vacuity and torsion sharpness**: concrete instantiations on `{0, 1, 3} ⊆ ℤ` verify the
   modeling lemma on nontrivial inputs, while `ZMod n` (`n ≥ 2`) admits no injective homomorphism
   into `ℤ` and `Fin 2 → ZMod 2` gives an explicit finite-group counterexample showing that
   `[IsAddTorsionFree G]` cannot be dropped from `Finset.exists_isAddFreimanIso_zmod`.

## Main declarations

* `AddCommGroup.exists_addEquiv_fin_int_closure`: isomorphism `AddSubgroup.closure (A : Set G) ≃+
  (Fin r → ℤ)` for finite `A` in a torsion-free abelian group.
* `AddCommGroup.exists_addMonoidHom_int_injOn_closure`: group homomorphism
  `AddSubgroup.closure (A : Set G) →+ ℤ` injective on any finite subset `T`.
* `AddCommGroup.exists_addMonoidHom_int_injOn_of_subset_closure`: variant for finite `S ⊆ G`
  lying in `AddSubgroup.closure (A : Set G)`.
* `Finset.exists_isAddFreimanIso_zmod`: Ruzsa's finite-torsion modeling lemma into `ZMod N`.
* `Finset.exists_isAddFreimanIso_zmod_zero_one_three`,
  `Finset.isAddFreimanIso_zmod_seven_zero_one_three`: concrete integer modeling witnesses.
* `AddCommGroup.addMonoidHom_int_eq_zero_of_torsion`,
  `AddCommGroup.not_exists_addMonoidHom_zmod_int_injOn`,
  `Finset.not_exists_isAddFreimanIso_zmod_fin_zmod_two`: torsion obstruction witnesses.

## References

* D. Krachun, F. Petrov, *Tight lower bound on $|A+\lambda A|$ for algebraic integer $\lambda$*,
  arXiv:2311.09399 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators Pointwise

namespace AddCommGroup

private def baseProj (r : ℕ) (M : ℤ) : (Fin r → ℤ) →+ ℤ where
  toFun v := ∑ j : Fin r, M ^ (j : ℕ) * v j
  map_zero' := by simp
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]

private theorem baseProj_eq_zero_of_abs_lt :
    ∀ {r : ℕ} {M : ℤ} (_ : 0 < M) {u : Fin r → ℤ} (_ : ∀ j, |u j| < M),
      baseProj r M u = 0 → u = 0
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | r + 1, M, hM, u, hu, hsum => by
    have hsplit : baseProj (r + 1) M u =
        u 0 + M * baseProj r M (fun j : Fin r ↦ u j.succ) := by
      simp only [baseProj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.sum_univ_succ,
        Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ', mul_assoc, Finset.mul_sum]
    rw [hsplit] at hsum
    have hdvd : M ∣ u 0 := ⟨-baseProj r M (fun j : Fin r ↦ u j.succ), by linarith⟩
    have hu0 : u 0 = 0 := by
      by_contra hne
      have hdvd_nat : M.natAbs ∣ (u 0).natAbs := Int.natAbs_dvd_natAbs.mpr hdvd
      have hle_nat : M.natAbs ≤ (u 0).natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hdvd_nat
      have hle : M ≤ |u 0| := by
        rw [Int.abs_eq_natAbs, ← Int.natAbs_of_nonneg hM.le]
        exact Int.ofNat_le.mpr hle_nat
      exact (hu 0).not_ge hle
    rw [hu0, zero_add] at hsum
    have htail0 : baseProj r M (fun j : Fin r ↦ u j.succ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left hM.ne'
    have htail := baseProj_eq_zero_of_abs_lt hM (fun j ↦ hu j.succ) htail0
    ext i
    refine Fin.cases hu0 (fun j ↦ ?_) i
    exact congr_fun htail j

private theorem exists_addMonoidHom_fin_int_injOn (r : ℕ) (T : Finset (Fin r → ℤ)) :
    ∃ φ : (Fin r → ℤ) →+ ℤ, Set.InjOn φ (T : Set (Fin r → ℤ)) := by
  classical
  let B : ℕ := T.sup fun x ↦ T.sup fun y ↦ Finset.univ.sup fun j : Fin r ↦ (x j - y j).natAbs
  let M : ℤ := (B : ℤ) + 1
  have hM : 0 < M := by positivity
  refine ⟨baseProj r M, fun x hx y hy hxy ↦ ?_⟩
  have hdiff : baseProj r M (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  have hbound : ∀ j : Fin r, |(x - y) j| < M := fun j ↦ by
    have h1 : (x j - y j).natAbs ≤
        Finset.univ.sup fun i : Fin r ↦ (x i - y i).natAbs :=
      Finset.le_sup (f := fun i : Fin r ↦ (x i - y i).natAbs) (Finset.mem_univ j)
    have h2 : (Finset.univ.sup fun i : Fin r ↦ (x i - y i).natAbs) ≤
        T.sup fun y' ↦ Finset.univ.sup fun i : Fin r ↦ (x i - y' i).natAbs :=
      Finset.le_sup (f := fun y' ↦ Finset.univ.sup fun i : Fin r ↦ (x i - y' i).natAbs) hy
    have h3 : (T.sup fun y' ↦ Finset.univ.sup fun i : Fin r ↦ (x i - y' i).natAbs) ≤ B :=
      Finset.le_sup (f := fun x' ↦
        T.sup fun y' ↦ Finset.univ.sup fun i : Fin r ↦ (x' i - y' i).natAbs) hx
    have hle : (x j - y j).natAbs ≤ B := h1.trans (h2.trans h3)
    have hleZ : |(x - y) j| ≤ (B : ℤ) := by
      rw [Pi.sub_apply, Int.abs_eq_natAbs]
      exact Int.ofNat_le.mpr hle
    linarith
  exact sub_eq_zero.mp (baseProj_eq_zero_of_abs_lt hM hbound hdiff)

/-- A finitely generated subgroup `AddSubgroup.closure (A : Set G)` of a torsion-free abelian
group `G` is free abelian of finite rank `r`. -/
theorem exists_addEquiv_fin_int_closure {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (A : Finset G) :
    ∃ r : ℕ, Nonempty (AddSubgroup.closure (A : Set G) ≃+ (Fin r → ℤ)) := by
  have htorsG : Module.IsTorsionFree ℤ G := Module.IsTorsionFree.of_smul_eq_zero fun n x hn ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · refine Or.inr ?_
      have hnat : n.natAbs • x = 0 := by
        rcases Int.natAbs_eq n with h | h
        · rw [← natCast_zsmul, ← h]; exact hn
        · rw [h, neg_smul, natCast_zsmul, neg_eq_zero] at hn; exact hn
      exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (Int.natAbs_ne_zero.mpr hn0)
        (AddCommute.all x 0) (by simpa using hnat)
  let S : Submodule ℤ G := Submodule.span ℤ (A : Set G)
  have hfin : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ A.finite_toSet
  have htorsS : Module.IsTorsionFree ℤ S :=
    Function.Injective.moduleIsTorsionFree S.subtype Subtype.val_injective fun _ _ ↦ rfl
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := S)
  let e₀ : AddSubgroup.closure (A : Set G) ≃+ S :=
    { toFun := fun x ↦ ⟨x.val, by
        rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure]
        exact x.property⟩
      invFun := fun x ↦ ⟨x.val, by
        rw [← Submodule.span_int_eq_addSubgroupClosure]
        exact x.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let e₁ : S ≃+ (Fin r → ℤ) := b.equivFun.toAddEquiv
  exact ⟨r, ⟨e₀.trans e₁⟩⟩

/-- **Integer linear projection**: for any finite `A : Finset G` in a torsion-free abelian
group `G` and any finite subset `T` of `AddSubgroup.closure (A : Set G)`, there is an additive
homomorphism `φ : AddSubgroup.closure (A : Set G) →+ ℤ` injective on `T`. -/
theorem exists_addMonoidHom_int_injOn_closure {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (A : Finset G) (T : Finset (AddSubgroup.closure (A : Set G))) :
    ∃ φ : AddSubgroup.closure (A : Set G) →+ ℤ,
      Set.InjOn φ (T : Set (AddSubgroup.closure (A : Set G))) := by
  classical
  obtain ⟨r, ⟨e⟩⟩ := exists_addEquiv_fin_int_closure A
  obtain ⟨ψ, hψ⟩ := exists_addMonoidHom_fin_int_injOn r (T.image e)
  refine ⟨ψ.comp e.toAddMonoidHom, fun x hx y hy hxy ↦ ?_⟩
  have hxe : e x ∈ T.image e := Finset.mem_image_of_mem e hx
  have hye : e y ∈ T.image e := Finset.mem_image_of_mem e hy
  exact e.injective (hψ hxe hye hxy)

/-- Variant of `AddCommGroup.exists_addMonoidHom_int_injOn_closure` for a finite subset `S ⊆ G`
contained in `AddSubgroup.closure (A : Set G)`. -/
theorem exists_addMonoidHom_int_injOn_of_subset_closure {G : Type*} [AddCommGroup G]
    [IsAddTorsionFree G] {A S : Finset G}
    (hSA : (S : Set G) ⊆ AddSubgroup.closure (A : Set G)) :
    ∃ φ : AddSubgroup.closure (A : Set G) →+ ℤ,
      ∀ ⦃x⦄ (hx : x ∈ S) ⦃y⦄ (hy : y ∈ S),
        φ ⟨x, hSA hx⟩ = φ ⟨y, hSA hy⟩ → x = y := by
  classical
  let T : Finset (AddSubgroup.closure (A : Set G)) :=
    S.attach.image fun x ↦ ⟨x.val, hSA x.property⟩
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_int_injOn_closure A T
  refine ⟨φ, fun x hx y hy hxy ↦ ?_⟩
  have hxT : (⟨x, hSA hx⟩ : AddSubgroup.closure (A : Set G)) ∈ T :=
    Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach S _, rfl⟩
  have hyT : (⟨y, hSA hy⟩ : AddSubgroup.closure (A : Set G)) ∈ T :=
    Finset.mem_image.mpr ⟨⟨y, hy⟩, Finset.mem_attach S _, rfl⟩
  exact congr_arg Subtype.val (hφ hxT hyT hxy)

/-- Every homomorphism from a torsion group into `ℤ` is identically zero. -/
theorem addMonoidHom_int_eq_zero_of_torsion {G : Type*} [AddGroup G]
    (hG : ∀ x : G, ∃ n : ℕ, 0 < n ∧ n • x = 0) (φ : G →+ ℤ) : φ = 0 := by
  ext x
  obtain ⟨n, hn, hnx⟩ := hG x
  have hmul : (n : ℤ) * φ x = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul, hnx, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (Int.ofNat_ne_zero.mpr hn.ne')

/-- For `n ≥ 2`, `ZMod n` admits no homomorphism into `ℤ` injective on `Set.univ`. -/
theorem not_exists_addMonoidHom_zmod_int_injOn {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    ¬ ∃ φ : ZMod n →+ ℤ, Set.InjOn φ (Set.univ : Set (ZMod n)) := by
  rintro ⟨φ, hφ⟩
  have hzero : φ = 0 := addMonoidHom_int_eq_zero_of_torsion
    (fun x ↦ ⟨n, Nat.pos_of_ne_zero (NeZero.ne n), by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]⟩) φ
  have h01 : (0 : ZMod n) = 1 :=
    hφ (Set.mem_univ 0) (Set.mem_univ 1) (by rw [hzero]; rfl)
  have : Fact (1 < n) := ⟨by omega⟩
  exact zero_ne_one h01

end AddCommGroup

namespace Finset

private theorem mem_closure_of_mem_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} : ∀ {k : ℕ} {x : G}, x ∈ k • A → x ∈ AddSubgroup.closure (A : Set G)
  | 0, x, hx => by
    rw [zero_nsmul, Finset.mem_zero] at hx
    subst hx
    exact (AddSubgroup.closure (A : Set G)).zero_mem
  | k + 1, x, hx => by
    rw [succ_nsmul, Finset.mem_add] at hx
    obtain ⟨y, hy, a, ha, rfl⟩ := hx
    exact (AddSubgroup.closure (A : Set G)).add_mem
      (mem_closure_of_mem_nsmul hy) (AddSubgroup.subset_closure ha)

private theorem multiset_sum_mem_nsmul {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} (m : Multiset G) (hm : ∀ x ∈ m, x ∈ A) :
    m.sum ∈ (Multiset.card m) • A := by
  induction m using Multiset.induction_on with
  | empty => simp [Finset.mem_zero]
  | cons a m ih =>
    have ha : a ∈ A := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ x ∈ m, x ∈ A := fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.card_cons, succ_nsmul, Multiset.sum_cons, add_comm a m.sum]
    exact Finset.add_mem_add (ih hm') ha

private theorem multiset_sum_mem_closure {G : Type*} [AddCommGroup G]
    {A : Finset G} (m : Multiset G) (hm : ∀ x ∈ m, x ∈ AddSubgroup.closure (A : Set G)) :
    m.sum ∈ AddSubgroup.closure (A : Set G) := by
  induction m using Multiset.induction_on with
  | empty => simp [(AddSubgroup.closure (A : Set G)).zero_mem]
  | cons a m ih =>
    rw [Multiset.sum_cons]
    exact (AddSubgroup.closure (A : Set G)).add_mem
      (hm a (Multiset.mem_cons_self a m))
      (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))

private theorem int_eq_zero_of_dvd_of_abs_lt {p : ℕ} {z : ℤ}
    (hz : |z| < (p : ℤ)) (hdvd : (p : ℤ) ∣ z) : z = 0 := by
  by_contra hzne
  have hdvd_nat : p ∣ z.natAbs := Int.ofNat_dvd_left.mp hdvd
  have hle_nat : p ≤ z.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hzne) hdvd_nat
  have hle : (p : ℤ) ≤ |z| := by rw [Int.abs_eq_natAbs]; exact Int.ofNat_le.mpr hle_nat
  exact hz.not_ge hle

private theorem sum_cast_zmod_eq_mul_map {G : Type*} [AddCommGroup G] {A : Finset G}
    {p : ℕ} (f : AddSubgroup.closure (A : Set G) →+ ℤ) (r : (ZMod p)ˣ)
    (y : G → ℕ)
    (hy : ∀ (x : G) (hx : x ∈ AddSubgroup.closure (A : Set G)),
      (y x : ZMod p) = (r : ZMod p) * (f ⟨x, hx⟩ : ZMod p))
    (m : Multiset G) (hm : ∀ x ∈ m, x ∈ AddSubgroup.closure (A : Set G)) :
    ((m.map fun x ↦ (y x : ℤ)).sum : ZMod p) =
      (r : ZMod p) * (f ⟨m.sum, multiset_sum_mem_closure m hm⟩ : ZMod p) := by
  induction m using Multiset.induction_on with
  | empty =>
    have h0 : (⟨(0 : Multiset G).sum, multiset_sum_mem_closure 0 hm⟩ :
        AddSubgroup.closure (A : Set G)) = 0 := by
      ext; simp
    rw [Multiset.map_zero, Multiset.sum_zero, Int.cast_zero, h0, map_zero, Int.cast_zero,
      mul_zero]
  | cons a m ih =>
    have ha : a ∈ AddSubgroup.closure (A : Set G) := hm a (Multiset.mem_cons_self a m)
    have hm' : ∀ x ∈ m, x ∈ AddSubgroup.closure (A : Set G) :=
      fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx)
    have hsplit : (⟨(a ::ₘ m).sum, multiset_sum_mem_closure (a ::ₘ m) hm⟩ :
        AddSubgroup.closure (A : Set G)) =
        ⟨a, ha⟩ + ⟨m.sum, multiset_sum_mem_closure m hm'⟩ := by
      ext; exact Multiset.sum_cons a m
    rw [Multiset.map_cons, Multiset.sum_cons, Int.cast_add, Int.cast_natCast, hy a ha, ih hm',
      hsplit, map_add, Int.cast_add, mul_add]

private theorem sum_cast_zmod_eq_map_sum {G : Type*} {N : ℕ} (y : G → ℕ)
    (m : Multiset G) :
    ((m.map fun x ↦ (y x : ℤ)).sum : ZMod N) = (m.map fun x ↦ (y x : ZMod N)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]

/-- **Ruzsa's finite-torsion modeling lemma**: for any nonempty finite subset `A` of a
torsion-free abelian group `G`, integer `s ≥ 1`, and modulus `N` with
`2 * #(s • A - s • A) ≤ N + 1`, there exist a subset `A' ⊆ A` with `#A ≤ s * #A'` and a map
`φ : G → ZMod N` inducing an additive Freiman `s`-isomorphism from `A'` onto `A'.image φ`. -/
theorem exists_isAddFreimanIso_zmod {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    [DecidableEq G] {A : Finset G} (hA : A.Nonempty) {s N : ℕ} (hs : 1 ≤ s)
    (hN : 2 * #(s • A - s • A) ≤ N + 1) :
    ∃ (A' : Finset G) (φ : G → ZMod N),
      A' ⊆ A ∧ #A ≤ s * #A' ∧
        IsAddFreimanIso s (A' : Set G) ((A'.image φ) : Set (ZMod N)) φ := by
  classical
  let H := AddSubgroup.closure (A : Set G)
  let S : Finset G := s • A - s • A
  have hsA : (s • A).Nonempty := hA.nsmul
  have h0S : (0 : G) ∈ S := hsA.zero_mem_sub
  have hS_pos : 1 ≤ #S := Finset.card_pos.mpr ⟨0, h0S⟩
  have hN_pos : 1 ≤ N := by dsimp only [S] at hS_pos; omega
  have hSH : ∀ {x : G}, x ∈ S → x ∈ H := fun hx ↦ by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_sub.mp hx
    exact H.sub_mem (mem_closure_of_mem_nsmul hu) (mem_closure_of_mem_nsmul hv)
  let T_S : Finset H := S.attach.image fun x ↦ ⟨x.val, hSH x.property⟩
  have h0T : (0 : H) ∈ T_S :=
    Finset.mem_image.mpr ⟨⟨0, h0S⟩, Finset.mem_attach S _, Subtype.ext rfl⟩
  obtain ⟨f, hf_inj⟩ := AddCommGroup.exists_addMonoidHom_int_injOn_closure A T_S
  have hf_zero_iff : ∀ {u : G} (hu : u ∈ S), f ⟨u, hSH hu⟩ = 0 ↔ u = 0 := fun {u} hu ↦ by
    constructor
    · intro hfu
      have huT : (⟨u, hSH hu⟩ : H) ∈ T_S :=
        Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach S _, rfl⟩
      have heq : (⟨u, hSH hu⟩ : H) = 0 := hf_inj huT h0T (by simpa using hfu)
      exact congr_arg Subtype.val heq
    · rintro rfl
      have : (⟨0, hSH hu⟩ : H) = 0 := rfl
      rw [this, map_zero]
  let B : ℕ := T_S.sup fun x ↦ (f x).natAbs
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (B + 1)
  have : Fact p.Prime := ⟨hp⟩
  have hp_lt_f : ∀ {u : G} (hu : u ∈ S), (f ⟨u, hSH hu⟩).natAbs < p := fun {u} hu ↦ by
    have huT : (⟨u, hSH hu⟩ : H) ∈ T_S :=
      Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_attach S _, rfl⟩
    exact Nat.lt_of_le_of_lt (Finset.le_sup (f := fun x : H ↦ (f x).natAbs) huT) hp_ge
  have hf_zmod_ne_zero : ∀ {u : G} (hu : u ∈ S), u ≠ 0 → (f ⟨u, hSH hu⟩ : ZMod p) ≠ 0 := by
    intro u hu hu0 hcast
    have hdvd : (p : ℤ) ∣ f ⟨u, hSH hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcast
    have hlt : |f ⟨u, hSH hu⟩| < (p : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact Int.ofNat_lt.mpr (hp_lt_f hu)
    exact hu0 ((hf_zero_iff hu).mp (int_eq_zero_of_dvd_of_abs_lt hlt hdvd))
  let K : ℕ := (p - 1) / N
  let badMod : Finset (ZMod p) :=
    ((Finset.Icc 1 K).image fun m : ℕ ↦ ((m * N : ℕ) : ZMod p)) ∪
      ((Finset.Icc 1 K).image fun m : ℕ ↦ -((m * N : ℕ) : ZMod p))
  have hbadMod_card : #badMod ≤ 2 * K := by
    calc
      #badMod ≤ #((Finset.Icc 1 K).image fun m : ℕ ↦ ((m * N : ℕ) : ZMod p)) +
          #((Finset.Icc 1 K).image fun m : ℕ ↦ -((m * N : ℕ) : ZMod p)) :=
        Finset.card_union_le _ _
      _ ≤ #(Finset.Icc 1 K) + #(Finset.Icc 1 K) :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * K := by simp [Nat.card_Icc]; omega
  have hbadMod_mem : ∀ {k : ℤ}, k ≠ 0 → |k| * (N : ℤ) < (p : ℤ) →
      ((k * (N : ℤ) : ℤ) : ZMod p) ∈ badMod := by
    intro k hk0 hklt
    let m : ℕ := k.natAbs
    have hm_pos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk0)
    have hmN_lt : m * N < p := by
      have hklt' : ((m * N : ℕ) : ℤ) < (p : ℤ) := by
        rw [Nat.cast_mul]
        change (k.natAbs : ℤ) * (N : ℤ) < (p : ℤ)
        rw [← Int.abs_eq_natAbs]
        exact hklt
      exact Int.ofNat_lt.mp hklt'
    have hm_le_K : m ≤ K := (Nat.le_div_iff_mul_le hN_pos).mpr (Nat.le_pred_of_lt hmN_lt)
    have hm_mem : m ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hm_pos, hm_le_K⟩
    rcases le_total 0 k with hk_nonneg | hk_nonpos
    · have hkm : k = (m : ℤ) := (Int.natAbs_of_nonneg hk_nonneg).symm
      rw [hkm]
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m, hm_mem, ?_⟩)
      push_cast; rfl
    · have hkm : k = -(m : ℤ) := by
        have := Int.ofNat_natAbs_of_nonpos hk_nonpos
        linarith
      rw [hkm]
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m, hm_mem, ?_⟩)
      push_cast; ring
  let badFor : G → Finset (ZMod p)ˣ := fun u ↦
    if hu : u ∈ S.erase 0 then
      Finset.univ.filter fun r : (ZMod p)ˣ ↦
        (r : ZMod p) * (f ⟨u, hSH (Finset.mem_of_mem_erase hu)⟩ : ZMod p) ∈ badMod
    else ∅
  have hbadFor_card : ∀ u ∈ S.erase 0, #(badFor u) ≤ 2 * K := fun u hu ↦ by
    have huS : u ∈ S := Finset.mem_of_mem_erase hu
    have hu0 : u ≠ 0 := Finset.ne_of_mem_erase hu
    have hc0 : (f ⟨u, hSH huS⟩ : ZMod p) ≠ 0 := hf_zmod_ne_zero huS hu0
    let g : (ZMod p)ˣ → ZMod p := fun r ↦ (r : ZMod p) * (f ⟨u, hSH huS⟩ : ZMod p)
    have hg_inj : Function.Injective g := fun r₁ r₂ h ↦ by
      have h' : (r₁ : ZMod p) = (r₂ : ZMod p) := mul_right_cancel₀ hc0 h
      exact Units.val_injective h'
    have himg : ((badFor u).image g) ⊆ badMod := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
      simp only [badFor, hu, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr
    calc
      #(badFor u) = #((badFor u).image g) := (Finset.card_image_of_injective _ hg_inj).symm
      _ ≤ #badMod := Finset.card_le_card himg
      _ ≤ 2 * K := hbadMod_card
  let allBad : Finset (ZMod p)ˣ := (S.erase 0).biUnion badFor
  have hallBad_lt : #allBad < Fintype.card (ZMod p)ˣ := by
    calc
      #allBad ≤ ∑ u ∈ S.erase 0, #(badFor u) := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ S.erase 0, (2 * K) := Finset.sum_le_sum hbadFor_card
      _ = #(S.erase 0) * (2 * K) := Finset.sum_const _
      _ = (#S - 1) * (2 * K) := by rw [Finset.card_erase_of_mem h0S]
      _ = (2 * (#S - 1)) * K := by ring
      _ ≤ (N - 1) * K := Nat.mul_le_mul_right K (by dsimp only [S] at *; omega)
      _ < p - 1 := by
        rcases Nat.eq_zero_or_pos K with hK0 | hKpos
        · rw [hK0, mul_zero]; exact Nat.sub_pos_of_lt hp.one_lt
        · calc
            (N - 1) * K < N * K :=
              Nat.mul_lt_mul_of_pos_right (Nat.sub_lt hN_pos zero_lt_one) hKpos
            _ ≤ p - 1 := Nat.mul_div_le (p - 1) N
      _ = Fintype.card (ZMod p)ˣ := (ZMod.card_units p).symm
  have hr_exists : ∃ r : (ZMod p)ˣ, r ∉ allBad := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (ZMod p)ˣ) ⊆ allBad := fun r _ ↦ hall r
    exact hallBad_lt.not_ge (Finset.card_le_card hsub)
  obtain ⟨r, hr⟩ := hr_exists
  have hr_good : ∀ {u : G} (hu : u ∈ S), u ≠ 0 →
      (r : ZMod p) * (f ⟨u, hSH hu⟩ : ZMod p) ∉ badMod := by
    intro u hu hu0 hmem
    apply hr
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, hu⟩, ?_⟩
    simp only [badFor, Finset.mem_erase.mpr ⟨hu0, hu⟩, ↓reduceDIte, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact hmem
  let y : G → ℕ := fun x ↦
    if hx : x ∈ H then ((r : ZMod p) * (f ⟨x, hx⟩ : ZMod p)).val else 0
  have hy_spec : ∀ (x : G) (hx : x ∈ H), (y x : ZMod p) = (r : ZMod p) * (f ⟨x, hx⟩ : ZMod p) :=
    fun x hx ↦ by
      simp only [y, hx, ↓reduceDIte]
      exact ZMod.natCast_zmod_val _
  have hy_lt : ∀ x : G, y x < p := fun x ↦ by
    by_cases hx : x ∈ H
    · simp only [y, hx, ↓reduceDIte]; exact ZMod.val_lt _
    · simp only [y, hx, ↓reduceDIte]; exact hp.pos
  let D : ℕ := (p - 1) / s
  let W : ℕ := D + 1
  have hW_pos : 0 < W := Nat.succ_pos D
  have hp_lt_sW : p - 1 < s * W := by
    have hdiv : p - 1 = (p - 1) % s + s * D := (Nat.mod_add_div (p - 1) s).symm
    have hmod : (p - 1) % s < s := Nat.mod_lt (p - 1) hs
    have hmul : s * W = s * D + s := by simp [W, mul_add]
    omega
  have hy_div_lt : ∀ x : G, y x / W < s := fun x ↦
    (Nat.div_lt_iff_lt_mul hW_pos).mpr (Nat.lt_of_le_of_lt (Nat.le_pred_of_lt (hy_lt x)) hp_lt_sW)
  let bucket : ℕ → Finset G := fun j ↦ A.filter fun a ↦ y a / W = j
  obtain ⟨j₀, _, hj₀_max⟩ :=
    Finset.exists_max_image (Finset.range s) (fun j ↦ #(bucket j)) ⟨0, Finset.mem_range.mpr hs⟩
  let A' : Finset G := bucket j₀
  have hA'_sub : A' ⊆ A := Finset.filter_subset _ _
  have hA_card : #A ≤ s * #A' := by
    have hfib : #A = ∑ j ∈ Finset.range s, #(bucket j) :=
      Finset.card_eq_sum_card_fiberwise fun a _ ↦ Finset.mem_range.mpr (hy_div_lt a)
    calc
      #A = ∑ j ∈ Finset.range s, #(bucket j) := hfib
      _ ≤ ∑ _ ∈ Finset.range s, #A' := Finset.sum_le_sum fun j hj ↦ hj₀_max j hj
      _ = s * #A' := by simp
  let φ : G → ZMod N := fun x ↦ (y x : ZMod N)
  have hmap_sum : ∀ {s₁ s₂ : Multiset G},
      (∀ x ∈ s₁, x ∈ A') → (∀ x ∈ s₂, x ∈ A') →
      Multiset.card s₁ = s → Multiset.card s₂ = s →
      ((s₁.map φ).sum = (s₂.map φ).sum ↔ s₁.sum = s₂.sum) := by
    intro s₁ s₂ hs₁A' hs₂A' hcard₁ hcard₂
    have hs₁A : ∀ x ∈ s₁, x ∈ A := fun x hx ↦ hA'_sub (hs₁A' x hx)
    have hs₂A : ∀ x ∈ s₂, x ∈ A := fun x hx ↦ hA'_sub (hs₂A' x hx)
    have hs₁H : ∀ x ∈ s₁, x ∈ H := fun x hx ↦ AddSubgroup.subset_closure (hs₁A x hx)
    have hs₂H : ∀ x ∈ s₂, x ∈ H := fun x hx ↦ AddSubgroup.subset_closure (hs₂A x hx)
    let Y₁ : ℤ := (s₁.map fun x ↦ (y x : ℤ)).sum
    let Y₂ : ℤ := (s₂.map fun x ↦ (y x : ℤ)).sum
    let z : ℤ := Y₁ - Y₂
    have hbucket_bounds : ∀ {m : Multiset G},
        (∀ x ∈ m, x ∈ A') → Multiset.card m = s →
        (s : ℤ) * ((j₀ * W : ℕ) : ℤ) ≤ (m.map fun x ↦ (y x : ℤ)).sum ∧
          (m.map fun x ↦ (y x : ℤ)).sum ≤ (s : ℤ) * ((j₀ * W : ℕ) : ℤ) + (s : ℤ) * (D : ℤ) := by
      intro m hmA' hcm
      have hlo : ∀ x ∈ m, ((j₀ * W : ℕ) : ℤ) ≤ (y x : ℤ) := fun x hx ↦ by
        have hbx : y x / W = j₀ := (Finset.mem_filter.mp (hmA' x hx)).2
        have hdiv : W * (y x / W) ≤ y x := Nat.mul_div_le (y x) W
        rw [hbx, mul_comm] at hdiv
        exact Int.ofNat_le.mpr hdiv
      have hhi : ∀ x ∈ m, (y x : ℤ) ≤ ((j₀ * W : ℕ) : ℤ) + (D : ℤ) := fun x hx ↦ by
        have hbx : y x / W = j₀ := (Finset.mem_filter.mp (hmA' x hx)).2
        have hlt : y x < W * (y x / W + 1) := Nat.lt_mul_div_succ (y x) hW_pos
        rw [hbx] at hlt
        have hleN : y x ≤ j₀ * W + D := by
          have : W * (j₀ + 1) = j₀ * W + D + 1 := by simp [W, add_mul, mul_add]; ring
          omega
        have hleZ : (y x : ℤ) ≤ ((j₀ * W + D : ℕ) : ℤ) := Int.ofNat_le.mpr hleN
        rwa [Nat.cast_add] at hleZ
      have hsum_lo : (Multiset.card m • ((j₀ * W : ℕ) : ℤ)) ≤ (m.map fun x ↦ (y x : ℤ)).sum := by
        have h1 : (m.map fun x ↦ (y x : ℤ)).card • ((j₀ * W : ℕ) : ℤ) ≤
            (m.map fun x ↦ (y x : ℤ)).sum :=
          Multiset.card_nsmul_le_sum fun t ht ↦ by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ht
            exact hlo x hx
        rwa [Multiset.card_map] at h1
      have hsum_hi : (m.map fun x ↦ (y x : ℤ)).sum ≤
          (Multiset.card m • (((j₀ * W : ℕ) : ℤ) + (D : ℤ))) := by
        have h1 : (m.map fun x ↦ (y x : ℤ)).sum ≤
            (m.map fun x ↦ (y x : ℤ)).card • (((j₀ * W : ℕ) : ℤ) + (D : ℤ)) :=
          Multiset.sum_le_card_nsmul _ _ fun t ht ↦ by
            obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ht
            exact hhi x hx
        rwa [Multiset.card_map] at h1
      rw [hcm, nsmul_eq_mul] at hsum_lo hsum_hi
      exact ⟨hsum_lo, by linarith⟩
    obtain ⟨hY₁_lo, hY₁_hi⟩ := hbucket_bounds hs₁A' hcard₁
    obtain ⟨hY₂_lo, hY₂_hi⟩ := hbucket_bounds hs₂A' hcard₂
    have hz_abs : |z| < (p : ℤ) := by
      have hsD : s * D ≤ p - 1 := Nat.mul_div_le (p - 1) s
      have hsD_lt : (s : ℤ) * (D : ℤ) < (p : ℤ) := by
        have hle : ((s * D : ℕ) : ℤ) ≤ ((p - 1 : ℕ) : ℤ) := Int.ofNat_le.mpr hsD
        have hp_le : ((p - 1 : ℕ) : ℤ) < (p : ℤ) :=
          Int.ofNat_lt.mpr (Nat.sub_lt hp.pos zero_lt_one)
        push_cast at hle
        linarith
      rw [abs_lt]
      constructor <;> dsimp only [z] <;> linarith
    have hz_modN : (z : ZMod N) = (s₁.map φ).sum - (s₂.map φ).sum := by
      dsimp only [z, Y₁, Y₂, φ]
      rw [Int.cast_sub, sum_cast_zmod_eq_map_sum y s₁, sum_cast_zmod_eq_map_sum y s₂]
    let u : G := s₁.sum - s₂.sum
    have huS : u ∈ S := by
      have hs₁_sum : s₁.sum ∈ s • A := hcard₁ ▸ multiset_sum_mem_nsmul s₁ hs₁A
      have hs₂_sum : s₂.sum ∈ s • A := hcard₂ ▸ multiset_sum_mem_nsmul s₂ hs₂A
      exact Finset.sub_mem_sub hs₁_sum hs₂_sum
    have hz_modp : (z : ZMod p) = (r : ZMod p) * (f ⟨u, hSH huS⟩ : ZMod p) := by
      have h1 := sum_cast_zmod_eq_mul_map f r y hy_spec s₁ hs₁H
      have h2 := sum_cast_zmod_eq_mul_map f r y hy_spec s₂ hs₂H
      have hsub : (⟨u, hSH huS⟩ : H) =
          ⟨s₁.sum, multiset_sum_mem_closure s₁ hs₁H⟩ -
            ⟨s₂.sum, multiset_sum_mem_closure s₂ hs₂H⟩ := by
        ext; rfl
      dsimp only [z, Y₁, Y₂]
      rw [Int.cast_sub, h1, h2, hsub, map_sub, Int.cast_sub, mul_sub]
    have hphi_iff_dvd : (s₁.map φ).sum = (s₂.map φ).sum ↔ (N : ℤ) ∣ z := by
      rw [← sub_eq_zero, ← hz_modN, ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hu_eq_zero : u = 0 ↔ s₁.sum = s₂.sum := sub_eq_zero
    rw [hphi_iff_dvd, ← hu_eq_zero]
    constructor
    · intro hdvd
      obtain ⟨k, hk⟩ := hdvd
      rcases eq_or_ne k 0 with rfl | hk0
      · have hz0 : z = 0 := by simpa using hk
        have hmul0 : (r : ZMod p) * (f ⟨u, hSH huS⟩ : ZMod p) = 0 := by
          rw [← hz_modp, hz0, Int.cast_zero]
        have hf0 : (f ⟨u, hSH huS⟩ : ZMod p) = 0 :=
          (mul_eq_zero.mp hmul0).resolve_left (Units.ne_zero r)
        by_contra hu0
        exact hf_zmod_ne_zero huS hu0 hf0
      · have hk_lt : |k| * (N : ℤ) < (p : ℤ) := by
          have hz_eq : |z| = |k| * (N : ℤ) := by
            rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg N)]
            ring
          rwa [← hz_eq]
        have hu0 : u ≠ 0 := by
          rintro hu_eq
          have hzmodp0 : (z : ZMod p) = 0 := by
            have huH : (⟨u, hSH huS⟩ : H) = 0 := Subtype.ext hu_eq
            rw [hz_modp, huH, map_zero, Int.cast_zero, mul_zero]
          have hpdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzmodp0
          have hz0 : z = 0 := int_eq_zero_of_dvd_of_abs_lt hz_abs hpdvd
          have hNk0 : (N : ℤ) * k = 0 := hk.symm.trans hz0
          rcases mul_eq_zero.mp hNk0 with hN0 | hk0'
          · exact (by omega : N ≠ 0) (Int.ofNat_eq_zero.mp hN0)
          · exact hk0 hk0'
        have hmem_bad : (r : ZMod p) * (f ⟨u, hSH huS⟩ : ZMod p) ∈ badMod := by
          rw [← hz_modp, hk, mul_comm (N : ℤ) k]
          exact hbadMod_mem hk0 hk_lt
        exact False.elim (hr_good huS hu0 hmem_bad)
    · intro hu0
      have hzmodp0 : (z : ZMod p) = 0 := by
        have huH : (⟨u, hSH huS⟩ : H) = 0 := Subtype.ext hu0
        rw [hz_modp, huH, map_zero, Int.cast_zero, mul_zero]
      have hpdvd : (p : ℤ) ∣ z := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).mp hzmodp0
      have hz0 : z = 0 := int_eq_zero_of_dvd_of_abs_lt hz_abs hpdvd
      rw [hz0]
      exact dvd_zero (N : ℤ)
  have hbij : Set.BijOn φ (A' : Set G) ((A'.image φ) : Set (ZMod N)) := by
    refine ⟨fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem φ ha), ?_, fun b hb ↦ ?_⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      have hs₁ : ∀ x ∈ Multiset.replicate s a₁, x ∈ A' := fun x hx ↦ by
        rw [Multiset.mem_replicate.mp hx |>.2]; exact Finset.mem_coe.mp ha₁
      have hs₂ : ∀ x ∈ Multiset.replicate s a₂, x ∈ A' := fun x hx ↦ by
        rw [Multiset.mem_replicate.mp hx |>.2]; exact Finset.mem_coe.mp ha₂
      have hrep_map : ((Multiset.replicate s a₁).map φ).sum =
          ((Multiset.replicate s a₂).map φ).sum := by
        simp [Multiset.map_replicate, heq]
      have hrep_sum : (Multiset.replicate s a₁).sum = (Multiset.replicate s a₂).sum :=
        (hmap_sum hs₁ hs₂ (Multiset.card_replicate s a₁) (Multiset.card_replicate s a₂)).mp
          hrep_map
      simp only [Multiset.sum_replicate] at hrep_sum
      exact IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (by omega : s ≠ 0)
        (AddCommute.all a₁ a₂) hrep_sum
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
      exact ⟨a, ha, rfl⟩
  exact ⟨A', φ, hA'_sub, hA_card, ⟨hbij, fun _ _ hsA' htA' hcs hct ↦
    hmap_sum hsA' htA' hcs hct⟩⟩

/-- Concrete non-vacuity instantiation of `Finset.exists_isAddFreimanIso_zmod` on
`{0, 1, 3} ⊆ ℤ` for `s = 2` and `N = 25`. -/
theorem exists_isAddFreimanIso_zmod_zero_one_three :
    ∃ (A' : Finset ℤ) (φ : ℤ → ZMod 25),
      A' ⊆ ({0, 1, 3} : Finset ℤ) ∧ 2 ≤ #A' ∧
        IsAddFreimanIso 2 (A' : Set ℤ) ((A'.image φ) : Set (ZMod 25)) φ := by
  have hA : ({0, 1, 3} : Finset ℤ).Nonempty := ⟨0, by decide⟩
  have hN : 2 * #((2 : ℕ) • ({0, 1, 3} : Finset ℤ) - 2 • {0, 1, 3}) ≤ 25 + 1 := by decide
  obtain ⟨A', φ, hsub, hcard, hiso⟩ :=
    exists_isAddFreimanIso_zmod hA (by decide : 1 ≤ 2) hN
  have hcard' : 2 ≤ #A' := by
    have h3 : #({0, 1, 3} : Finset ℤ) = 3 := by decide
    omega
  exact ⟨A', φ, hsub, hcard', hiso⟩

/-- Explicit global Freiman `2`-isomorphism witness on `{0, 1, 3} ⊆ ℤ` into `ZMod 7`. -/
theorem isAddFreimanIso_zmod_seven_zero_one_three :
    IsAddFreimanIso 2 (({0, 1, 3} : Finset ℤ) : Set ℤ)
      ((({0, 1, 3} : Finset ℤ).image ((↑) : ℤ → ZMod 7)) : Set (ZMod 7)) ((↑) : ℤ → ZMod 7) := by
  rw [isAddFreimanIso_two]
  refine ⟨⟨fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha), ?_, fun b hb ↦ ?_⟩, ?_⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      first | rfl | exact absurd hab (by decide)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact ⟨a, ha, rfl⟩
  · intro a ha b hb c hc d hd
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl <;> decide

/-- **Torsion sharpness for Ruzsa's modeling lemma**: in the finite torsion group
`Fin 2 → ZMod 2`, the full set `A = univ` (`#A = 4`) satisfies `2 * #(2 • A - 2 • A) ≤ 7 + 1`,
yet admits no `A' ⊆ A` with `#A ≤ 2 * #A'` that is Freiman `2`-isomorphic into `ZMod 7`. -/
theorem not_exists_isAddFreimanIso_zmod_fin_zmod_two :
    2 * #((2 : ℕ) • (Finset.univ : Finset (Fin 2 → ZMod 2)) - 2 • Finset.univ) ≤ 7 + 1 ∧
      ¬ ∃ (A' : Finset (Fin 2 → ZMod 2)) (φ : (Fin 2 → ZMod 2) → ZMod 7),
        #(Finset.univ : Finset (Fin 2 → ZMod 2)) ≤ 2 * #A' ∧
          IsAddFreimanIso 2 (A' : Set (Fin 2 → ZMod 2)) ((A'.image φ) : Set (ZMod 7)) φ := by
  refine ⟨?_, ?_⟩
  · have huniv : (2 : ℕ) • (Finset.univ : Finset (Fin 2 → ZMod 2)) - 2 • Finset.univ =
        Finset.univ := by
      ext x
      simp only [Finset.mem_sub, two_nsmul, Finset.mem_add]
      refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ?_⟩
      exact ⟨x, ⟨0, Finset.mem_univ _, x, Finset.mem_univ _, zero_add x⟩,
        0, ⟨0, Finset.mem_univ _, 0, Finset.mem_univ _, zero_add 0⟩, sub_zero x⟩
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    decide
  · rintro ⟨A', φ, hcard, hiso⟩
    have hA_card : #(Finset.univ : Finset (Fin 2 → ZMod 2)) = 4 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]; rfl
    have h2 : 2 ≤ #A' := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < #A')
    have hsum_eq : x + x = y + y := by
      have hx2 : x + x = 0 := funext fun i ↦ by fin_cases i <;> simp [CharTwo.add_self_eq_zero]
      have hy2 : y + y = 0 := funext fun i ↦ by fin_cases i <;> simp [CharTwo.add_self_eq_zero]
      rw [hx2, hy2]
    have hphi_eq : φ x + φ x = φ y + φ y :=
      ((isAddFreimanIso_two.mp hiso).2 x hx x hx y hy y hy).mpr hsum_eq
    have h42 : (4 : ZMod 7) * 2 = 1 := by decide
    have hphi_xy : φ x = φ y := by
      calc
        φ x = (4 : ZMod 7) * 2 * φ x := by rw [h42, one_mul]
        _ = (4 : ZMod 7) * (φ x + φ x) := by rw [mul_assoc, two_mul]
        _ = (4 : ZMod 7) * (φ y + φ y) := by rw [hphi_eq]
        _ = (4 : ZMod 7) * 2 * φ y := by rw [← two_mul, ← mul_assoc]
        _ = φ y := by rw [h42, one_mul]
    exact hxy (hiso.bijOn.injOn hx hy hphi_xy)

end Finset
