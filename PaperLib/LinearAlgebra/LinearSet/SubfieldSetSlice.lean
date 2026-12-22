module

public import PaperLib.LinearAlgebra.LinearSet.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import PaperLib.FieldTheory.FiniteDirection.Defs
import PaperLib.FieldTheory.FiniteDirection.Theorem
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Subfield-Linearity of Affine Point Sets via One-Dimensional Slice Reduction

Given a finite field `F` (`p = ringChar F`, `q = Nat.card F`), a finite-dimensional `F`-vector
space `V` with `2 ≤ finrank F V`, and `S ⊆ V` of size `q ^ (finrank F V - 1)` omitting a
direction, let `e` be maximal such that `p ^ e` divides all affine-line counts along
`affineDirectionSet F S`. When `2 < p ^ e`, `S` is a `K`-affine subspace for a subfield
`K : Subfield F` of size `p ^ e` (Storme–Sziklai 2001, Corollary 10; Ball 2008).

## References

* Olga Polverino, Paolo Santonastaso, John Sheekey, Ferdinando Zullo, *Divisible linear rank
  metric codes*, arXiv:2211.08180 (2022) (source licensed under CC BY 4.0).
-/
@[expose] public section
open scoped LinearAlgebra.Projectivization
namespace LinearAlgebra.LinearSet.SubfieldSetSlice
universe u v

/-- Largest subfield of `F` stabilizing `H : AddSubgroup V` (`{c : F | ∀ x ∈ H, c • x ∈ H}`). -/
def scalarStabilizerSubfield (F : Type u) [Field F] [Finite F] {V : Type v} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (H : AddSubgroup V) : Subfield F where
  carrier := {c : F | ∀ x ∈ H, c • x ∈ H}
  mul_mem' {a b} ha hb x hx := mul_smul a b x ▸ ha (b • x) (hb x hx)
  one_mem' x hx := (one_smul F x).symm ▸ hx
  add_mem' {a b} ha hb x hx := add_smul a b x ▸ H.add_mem (ha x hx) (hb x hx)
  zero_mem' x _ := (zero_smul F x).symm ▸ H.zero_mem
  neg_mem' {a} ha x hx := neg_smul a x ▸ H.neg_mem (ha x hx)
  inv_mem' {a} ha x hx := by
    have hfinV : Finite V := Module.finite_of_finite F
    have hfinH : Finite H := Subtype.finite
    by_cases ha0 : a = 0
    · rw [ha0, inv_zero, zero_smul]
      exact H.zero_mem
    · let mulMap : H → H := fun u ↦ ⟨a • u.val, ha u.val u.property⟩
      have hInj : Function.Injective mulMap := fun u₁ u₂ h ↦
        Subtype.ext (smul_right_injective V ha0 (congrArg Subtype.val h))
      obtain ⟨y, hy⟩ := (Finite.injective_iff_bijective.mp hInj).2 ⟨x, hx⟩
      have hay : a • y.val = x := congrArg Subtype.val hy
      rw [← hay, inv_smul_smul₀ ha0]
      exact y.property

/-- Membership criterion for `scalarStabilizerSubfield F H`. -/
@[scoped simp]
theorem mem_scalarStabilizerSubfield {F : Type u} [Field F] [Finite F] {V : Type v}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {H : AddSubgroup V} {c : F} :
    c ∈ scalarStabilizerSubfield F H ↔ ∀ x ∈ H, c • x ∈ H := Iff.rfl

/-- Promotion of `H : AddSubgroup V` to a submodule over `scalarStabilizerSubfield F H`. -/
def submoduleOfScalarStabilizer (F : Type u) [Field F] [Finite F] {V : Type v} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (H : AddSubgroup V) :
    Submodule (scalarStabilizerSubfield F H) V where
  carrier := H
  add_mem' := H.add_mem'
  zero_mem' := H.zero_mem'
  smul_mem' c x hx := c.property x hx

/-- Membership in `submoduleOfScalarStabilizer F H` agrees with membership in `H`. -/
@[scoped simp]
theorem mem_submoduleOfScalarStabilizer {F : Type u} [Field F] [Finite F] {V : Type v}
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {H : AddSubgroup V} {x : V} :
    x ∈ submoduleOfScalarStabilizer F H ↔ x ∈ H := Iff.rfl

private theorem exists_natCard_eq_ringChar_pow (F : Type u) [Field F] [Finite F] :
    ∃ r : ℕ, 1 ≤ r ∧ Nat.card F = ringChar F ^ r := by
  set p := ringChar F
  have hFact : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let instAlg : Algebra (ZMod p) F := ZMod.algebra F p
  refine ⟨Module.finrank (ZMod p) F, Module.finrank_pos, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]

private theorem linearized_coeffs_unique {F : Type u} [Field F] [Finite F] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Nat.card F = ringChar F ^ r) {c₁ c₂ : Fin r → F}
    (heq : ∀ x : F, ∑ k : Fin r, c₁ k * x ^ (ringChar F ^ (k : ℕ)) =
      ∑ k : Fin r, c₂ k * x ^ (ringChar F ^ (k : ℕ))) : c₁ = c₂ := by
  classical
  let instFinF : Fintype F := Fintype.ofFinite F
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  let polyOf : (Fin r → F) → Polynomial F := fun a ↦
    ∑ k : Fin r, Polynomial.C (a k) * Polynomial.X ^ (p ^ (k : ℕ))
  have hdeg : ∀ a : Fin r → F, (polyOf a).natDegree ≤ p ^ (r - 1) := fun a ↦
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le (a k) (p ^ (k : ℕ))).trans
        (Nat.pow_le_pow_right hp.pos (Nat.le_pred_of_lt k.isLt))
  have heval_poly : ∀ (a : Fin r → F) (x : F),
      (polyOf a).eval x = ∑ k : Fin r, a k * x ^ (p ^ (k : ℕ)) := fun a x ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hlt_card : p ^ (r - 1) < Nat.card F :=
    hcard ▸ Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hr Nat.one_pos)
  have hzero : polyOf c₁ - polyOf c₂ = 0 := by
    by_contra hne
    have hsub : (Finset.univ : Finset F).val ⊆ (polyOf c₁ - polyOf c₂).roots := fun x _ ↦
      (Polynomial.mem_roots hne).mpr <| by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, heval_poly, heval_poly, heq x, sub_self]
    have hle : Nat.card F ≤ (polyOf c₁ - polyOf c₂).roots.card := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Multiset.card_le_card ((Multiset.le_iff_subset Finset.univ.nodup).mpr hsub)
    have hdeg_sub := (Polynomial.natDegree_sub_le (polyOf c₁) (polyOf c₂)).trans
      (max_le (hdeg c₁) (hdeg c₂))
    have hroots_le := Polynomial.card_roots' (polyOf c₁ - polyOf c₂)
    omega
  have hpoly_eq : polyOf c₁ = polyOf c₂ := sub_eq_zero.mp hzero
  ext k
  have hcoeff : ∀ a : Fin r → F, (polyOf a).coeff (p ^ (k : ℕ)) = a k := fun a ↦ by
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      have hne : p ^ (j : ℕ) ≠ p ^ (k : ℕ) :=
        fun hpow ↦ hjk (Fin.ext (Nat.pow_right_injective hp.one_lt hpow))
      simp [hne.symm]
    · exact fun hnot ↦ absurd (Finset.mem_univ k) hnot
  rw [← hcoeff c₁, hpoly_eq, hcoeff c₂]

private theorem exists_linearized_coeffs {F : Type u} [Field F] [Finite F] {r : ℕ} (hr : 1 ≤ r)
    (hcard : Nat.card F = ringChar F ^ r) (φ : F →+ F) :
    ∃ c : Fin r → F, ∀ x : F, φ x = ∑ k : Fin r, c k * x ^ (ringChar F ^ (k : ℕ)) := by
  classical
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have hFact : Fact p.Prime := ⟨hp⟩
  let instAlg : Algebra (ZMod p) F := ZMod.algebra F p
  have hcard_fin : Nat.card F = p ^ Module.finrank (ZMod p) F := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hr_eq : r = Module.finrank (ZMod p) F :=
    Nat.pow_right_injective hp.one_lt (hcard.symm.trans hcard_fin)
  subst hr_eq
  let toLin : (F →+ F) → (F →ₗ[ZMod p] F) := fun ψ ↦
    { toFun := ψ, map_add' := ψ.map_add,
      map_smul' := fun a x ↦ by
        simp only [RingHom.id_apply]
        rw [← ZMod.natCast_zmod_val a, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul] }
  let evalHom : (Fin (Module.finrank (ZMod p) F) → F) → (F →+ F) := fun a ↦
    { toFun := fun x ↦ ∑ k : Fin (Module.finrank (ZMod p) F), a k * x ^ (p ^ (k : ℕ)),
      map_zero' := Finset.sum_eq_zero fun k _ ↦ by
        rw [zero_pow (pow_ne_zero (k : ℕ) hp.ne_zero), mul_zero],
      map_add' := fun x y ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [add_pow_char_pow, mul_add] }
  let Φ : (Fin (Module.finrank (ZMod p) F) → F) → (F →ₗ[ZMod p] F) := fun a ↦ toLin (evalHom a)
  have hΦ_inj : Function.Injective Φ := fun c₁ c₂ h ↦
    linearized_coeffs_unique hr hcard fun x ↦ LinearMap.congr_fun h x
  let eqv : (Fin (Module.finrank (ZMod p) F) → F) ≃ (F →ₗ[ZMod p] F) :=
    ((Module.finBasis (ZMod p) F).constr (ZMod p)).toEquiv
  obtain ⟨c, hc⟩ := (Finite.injective_iff_bijective.mp (eqv.symm.injective.comp hΦ_inj)).2
    (eqv.symm (toLin φ))
  exact ⟨c, fun x ↦ (LinearMap.congr_fun (eqv.symm.injective hc) x).symm⟩

/-- Every additive map `G : M →+ F` on a positive-dimensional space `M` over a finite field `F`
admits `m₀ ≠ 0` whose 1D slice controls `G (c • m) = c * G m` globally. -/
theorem exists_slice_controlling_scalar_homogeneity {F : Type u} {M : Type v} [Field F] [Finite F]
    [AddCommGroup M] [Module F M] [FiniteDimensional F M] (hm : 1 ≤ Module.finrank F M)
    (G : M →+ F) : ∃ m₀ : M, m₀ ≠ 0 ∧
      ∀ c : F, (∀ x : F, G ((c * x) • m₀) = c * G (x • m₀)) → ∀ m : M, G (c • m) = c * G m := by
  classical
  have hfinM : Finite M := Module.finite_of_finite F
  let instFinM : Fintype M := Fintype.ofFinite M
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  have hFact : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr, hcardF⟩ := exists_natCard_eq_ringChar_pow F
  set d := Module.finrank F M
  let b : Module.Basis (Fin d) F M := Module.finBasis F M
  let sliceHom : Fin d → (F →+ F) := fun j ↦
    { toFun := fun x ↦ G (x • b j), map_zero' := by rw [zero_smul, G.map_zero],
      map_add' := fun x y ↦ by rw [add_smul, G.map_add] }
  choose coeff hcoeff using fun j : Fin d ↦ exists_linearized_coeffs hr hcardF (sliceHom j)
  let α : Fin r → M → F := fun k m ↦ ∑ j : Fin d, coeff j k * (b.repr m j) ^ (p ^ (k : ℕ))
  have hG_sum : ∀ m : M, G m = ∑ k : Fin r, α k m := fun m ↦ by
    calc G m = ∑ j : Fin d, G ((b.repr m j) • b j) := by
          conv_lhs => rw [← b.sum_repr m]
          exact map_sum G _ _
      _ = ∑ j : Fin d, ∑ k : Fin r, coeff j k * (b.repr m j) ^ (p ^ (k : ℕ)) :=
          Finset.sum_congr rfl fun j _ ↦ hcoeff j (b.repr m j)
      _ = ∑ k : Fin r, α k m := Finset.sum_comm
  have hα_add : ∀ (k : Fin r) (m₁ m₂ : M), α k (m₁ + m₂) = α k m₁ + α k m₂ := fun k m₁ m₂ ↦ by
    dsimp only [α]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_add, add_apply, add_pow_char_pow, mul_add]
  have hα_smul : ∀ (k : Fin r) (c : F) (m : M), α k (c • m) = c ^ (p ^ (k : ℕ)) * α k m :=
    fun k c m ↦ by
      dsimp only [α]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_apply, smul_eq_mul, mul_pow]
      ring
  let Ksub : Fin r → Submodule F M := fun k ↦
    { carrier := {m : M | α k m = 0},
      zero_mem' := by
        change α k 0 = 0
        rw [← zero_smul F (0 : M), hα_smul, zero_pow (pow_ne_zero (k : ℕ) hp.ne_zero), zero_mul],
      add_mem' := fun {m₁ m₂} hm₁ hm₂ ↦ by
        change α k (m₁ + m₂) = 0
        rw [hα_add, hm₁, hm₂, add_zero],
      smul_mem' := fun c m hm_in ↦ by
        change α k (c • m) = 0
        rw [hα_smul, hm_in, mul_zero] }
  set Snz : Finset (Fin r) := Finset.univ.filter fun k : Fin r ↦ ∃ m : M, α k m ≠ 0
  by_cases hSnz : Snz.Nonempty
  · obtain ⟨k₀, hk₀⟩ := hSnz
    let badFin : Fin r → Finset M := fun k ↦ Finset.univ.filter fun m : M ↦ m ∈ Ksub k
    have hbad_card : ∀ k ∈ Snz, (badFin k).card ≤ Nat.card F ^ (d - 1) := fun k hk ↦ by
      obtain ⟨m₁, hm₁⟩ := (Finset.mem_filter.mp hk).2
      have hlt_top : Ksub k < ⊤ := lt_of_le_of_ne le_top fun htop ↦
        hm₁ ((htop ▸ trivial : m₁ ∈ Ksub k))
      have hdim_lt : Module.finrank F (Ksub k) < d := by
        simpa [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt_top
      have hs : (badFin k : Set M) = (Ksub k : Set M) := by
        ext m
        simp [badFin]
      have heq_c : (badFin k).card = Nat.card F ^ Module.finrank F (Ksub k) := by
        rw [← Set.ncard_coe_finset, hs, ← Nat.card_coe_set_eq (Ksub k : Set M)]
        exact Module.natCard_eq_pow_finrank (K := F) (V := Ksub k)
      exact heq_c ▸ Nat.pow_le_pow_right Nat.card_pos (Nat.le_pred_of_lt hdim_lt)
    have hunion_lt : (Snz.biUnion badFin).card < (Finset.univ : Finset M).card := by
      have h1 : (Snz.biUnion badFin).card ≤ Snz.card * Nat.card F ^ (d - 1) :=
        Finset.card_biUnion_le.trans
          ((Finset.sum_le_sum hbad_card).trans_eq (by rw [Finset.sum_const, smul_eq_mul]))
      have hSnz_le : Snz.card ≤ r := (Finset.card_le_univ Snz).trans_eq (Fintype.card_fin r)
      have hr_lt_q : r < Nat.card F := hcardF ▸ Nat.lt_pow_self hp.one_lt
      have huniv_card : (Finset.univ : Finset M).card = Nat.card F * Nat.card F ^ (d - 1) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
          Module.natCard_eq_pow_finrank (K := F) (V := M)]
        change Nat.card F ^ d = Nat.card F * Nat.card F ^ (d - 1)
        rw [← pow_succ', Nat.sub_add_cancel hm]
      have hstrict := Nat.mul_lt_mul_of_pos_right hr_lt_q (pow_pos (Nat.card_pos (α := F)) (d - 1))
      have hmul_le := Nat.mul_le_mul_right (Nat.card F ^ (d - 1)) hSnz_le
      omega
    obtain ⟨m₀, _, hm₀_not⟩ : ∃ m₀ ∈ (Finset.univ : Finset M), m₀ ∉ Snz.biUnion badFin := by
      by_contra hall
      push Not at hall
      have heq_u : Snz.biUnion badFin = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun x ↦ hall x (Finset.mem_univ x)
      exact lt_irrefl _ (heq_u ▸ hunion_lt)
    have hm₀_ne : m₀ ≠ 0 := fun h0 ↦ hm₀_not (Finset.mem_biUnion.mpr
      ⟨k₀, hk₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 ▸ (Ksub k₀).zero_mem⟩⟩)
    refine ⟨m₀, hm₀_ne, fun c hc m ↦ ?_⟩
    have hfun_eq : (fun k : Fin r ↦ α k m₀ * c ^ (p ^ (k : ℕ))) =
        (fun k : Fin r ↦ c * α k m₀) := linearized_coeffs_unique hr hcardF fun x ↦ by
      have hL : G ((c * x) • m₀) = ∑ k : Fin r, (α k m₀ * c ^ (p ^ (k : ℕ))) * x ^ (p ^ (k : ℕ)) :=
        (hG_sum _).trans <| Finset.sum_congr rfl fun k _ ↦ by
          rw [hα_smul, mul_pow]
          ring
      have hR : c * G (x • m₀) = ∑ k : Fin r, (c * α k m₀) * x ^ (p ^ (k : ℕ)) := by
        rw [hG_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hα_smul]
          ring
      rw [← hL, ← hR, hc x]
    rw [hG_sum (c • m), hG_sum m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hα_smul]
    by_cases hαkm : α k m = 0
    · rw [hαkm, mul_zero, mul_zero]
    · have hkSnz : k ∈ Snz := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨m, hαkm⟩⟩
      have hm₀_k : α k m₀ ≠ 0 := fun h0 ↦
        hm₀_not (Finset.mem_biUnion.mpr ⟨k, hkSnz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩)
      rw [mul_left_cancel₀ hm₀_k ((congr_fun hfun_eq k).trans (mul_comm c (α k m₀)))]
  · have hG_zero : ∀ m : M, G m = 0 := fun m ↦ (hG_sum m).trans <|
      Finset.sum_eq_zero fun k _ ↦ by_contra fun hne ↦
        hSnz ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨m, hne⟩⟩⟩
    have hnt : Nontrivial M := Module.finrank_pos_iff.mp hm
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M)
    exact ⟨m₀, hm₀, fun c _ m ↦ by rw [hG_zero (c • m), hG_zero m, mul_zero]⟩

/-- When `1 ≤ Module.finrank F V`, `S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, and `p ^ e`
(`1 ≤ e`) divides all determined-direction line counts, `affineDirectionSet F S` omits a direction.
-/
theorem exists_notMem_affineDirectionSet_of_dvd {F : Type u} {V : Type v} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 1 ≤ Module.finrank F V) {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1)) {e : ℕ} (he : 1 ≤ e)
    (hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard) :
    ∃ P₀ : ℙ F V, P₀ ∉ Projectivization.affineDirectionSet F S := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinP : Finite (ℙ F V) :=
    Finite.of_surjective (fun u : {v : V // v ≠ 0} ↦ Projectivization.mk F u.val u.property)
      fun P ↦ ⟨⟨P.rep, P.rep_ne_zero⟩, P.mk_rep⟩
  set p := ringChar F
  set q := Nat.card F
  set n := Module.finrank F V
  have hp : p.Prime := CharP.char_is_prime F p
  have hpe2 : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  obtain ⟨s₀, hs₀⟩ := (Set.ncard_pos (Set.toFinite S)).mp (hS ▸ pow_pos Nat.card_pos (n - 1))
  by_contra hall
  push Not at hall
  let T : Set V := S \ {s₀}
  have hT_card : T.ncard = q ^ (n - 1) - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hs₀), Set.ncard_singleton, hS]
  let projMap : T → ℙ F V := fun x ↦
    Projectivization.mk F (x.val - s₀) (sub_ne_zero.mpr (by simpa [T] using x.property.2))
  have hproj_surj : Function.Surjective projMap := fun P ↦ by
    have hs₀_in : s₀ ∈ S ∩ {w : V | w - s₀ ∈ P.submodule} :=
      ⟨hs₀, show s₀ - s₀ ∈ P.submodule from (sub_self s₀).symm ▸ P.submodule.zero_mem⟩
    have hpos_L : 0 < (S ∩ {w : V | w - s₀ ∈ P.submodule}).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨s₀, hs₀_in⟩
    have hge2 : 2 ≤ (S ∩ {w : V | w - s₀ ∈ P.submodule}).ncard :=
      le_trans hpe2 (Nat.le_of_dvd hpos_L (hdvd P (hall P) s₀))
    have hdiff_pos : 0 < ((S ∩ {w : V | w - s₀ ∈ P.submodule}) \ {s₀}).ncard := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hs₀_in), Set.ncard_singleton]
      omega
    obtain ⟨x, ⟨⟨hxS, hxP⟩, hxs₀⟩⟩ := (Set.ncard_pos (Set.toFinite _)).mp hdiff_pos
    have hsub_ne : x - s₀ ≠ 0 := sub_ne_zero.mpr (by simpa [Set.mem_singleton_iff] using hxs₀)
    refine ⟨⟨x, ⟨hxS, hxs₀⟩⟩, ?_⟩
    induction P using Projectivization.ind with | h d hd =>
    exact (Projectivization.mk_eq_mk_iff_mem_span hsub_ne hd).mpr
      (by simpa [Projectivization.submodule_mk] using hxP)
  have hcard_le : Nat.card (ℙ F V) ≤ T.ncard :=
    (Nat.card_coe_set_eq T) ▸ Nat.card_le_card_of_surjective projMap hproj_surj
  have hP_ge : q ^ (n - 1) ≤ Nat.card (ℙ F V) := by
    rw [Projectivization.card_of_finrank F V rfl]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.sub_lt hn Nat.one_pos))
  have hpow_pos : 0 < q ^ (n - 1) := pow_pos Nat.card_pos (n - 1)
  omega

private theorem char_two_bilinear_defect_eq_zero {F : Type u} [Field F] [Finite F] {r : ℕ}
    (hr2 : 2 ≤ r) (hcard : Nat.card F = 2 ^ r) (hchar : ringChar F = 2) (φ₁ φ₂ β : F →+ F)
    (hslice : ∀ (a μ : F), μ ≠ 0 → ∃ K' : Subfield F, 2 < Nat.card K' ∧ ∀ c ∈ K', ∀ t : F,
      φ₁ (c * t) + φ₂ (c * t * μ) + β (a * μ * (c * t)) + β (μ * (c * t) ^ 2) =
        c * (φ₁ t + φ₂ (t * μ) + β (a * μ * t) + β (μ * t ^ 2))) : β 1 = 0 := by
  classical
  let instFinF : Fintype F := Fintype.ofFinite F
  have hr1 : 1 ≤ r := by omega
  have hcard_rc : Nat.card F = ringChar F ^ r := by rw [hchar, hcard]
  have hpow_card : ∀ x : F, x ^ (2 ^ r) = x := fun x ↦
    (Nat.card_eq_fintype_card.symm.trans hcard) ▸ FiniteField.pow_card x
  obtain ⟨c₁, hc₁⟩ := exists_linearized_coeffs hr1 hcard_rc φ₁
  obtain ⟨c₂, hc₂⟩ := exists_linearized_coeffs hr1 hcard_rc φ₂
  obtain ⟨b, hb⟩ := exists_linearized_coeffs hr1 hcard_rc β
  simp_rw [hchar] at hc₁ hc₂ hb
  by_contra hβ1
  obtain ⟨i₀, hbi₀⟩ : ∃ i₀ : Fin r, b i₀ ≠ 0 := by
    by_contra hall_zero
    push Not at hall_zero
    exact hβ1 ((hb 1).trans (Finset.sum_eq_zero fun k _ ↦ by rw [hall_zero k, zero_mul]))
  let prevIdx : Fin r → Fin r := fun k ↦ ⟨(k.val + r - 1) % r, Nat.mod_lt _ (by omega)⟩
  let nextIdx : Fin r → Fin r := fun k ↦ ⟨(k.val + 1) % r, Nat.mod_lt _ (by omega)⟩
  let prevEquiv : Fin r ≃ Fin r :=
    { toFun := prevIdx, invFun := nextIdx,
      left_inv := fun k ↦ Fin.ext <| by
        dsimp only [prevIdx, nextIdx]
        by_cases hk0 : k.val = 0
        · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r), Nat.sub_add_cancel hr1,
            Nat.mod_self]
        · rw [show k.val + r - 1 = (k.val - 1) + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : k.val - 1 < r),
            Nat.sub_add_cancel (by omega : 1 ≤ k.val), Nat.mod_eq_of_lt k.isLt],
      right_inv := fun k ↦ Fin.ext <| by
        dsimp only [prevIdx, nextIdx]
        by_cases hkr : k.val + 1 = r
        · rw [hkr, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : r - 1 < r)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega : k.val + 1 < r),
            show k.val + 1 + r - 1 = k.val + r by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt k.isLt] }
  have hpow_next : ∀ (j : Fin r) (t : F), t ^ (2 ^ (j.val + 1)) = t ^ (2 ^ (nextIdx j).val) :=
    fun j t ↦ by
      dsimp only [nextIdx]
      by_cases hjr : j.val + 1 = r
      · rw [hjr, Nat.mod_self, pow_zero, pow_one]
        exact hpow_card t
      · rw [Nat.mod_eq_of_lt (by omega : j.val + 1 < r)]
  let D : Fin r → F → F → F := fun k a μ ↦
    c₁ k + c₂ k * μ ^ (2 ^ k.val) + b k * (a * μ) ^ (2 ^ k.val) +
      b (prevIdx k) * μ ^ (2 ^ (prevIdx k).val)
  have hψ_expand : ∀ (a μ t : F), φ₁ t + φ₂ (t * μ) + β (a * μ * t) + β (μ * t ^ 2) =
      ∑ k : Fin r, D k a μ * t ^ (2 ^ k.val) := fun a μ t ↦ by
    rw [hc₁ t, hc₂ (t * μ), hb (a * μ * t), hb (μ * t ^ 2)]
    have hstep : ∑ j : Fin r, b j * (μ * t ^ 2) ^ (2 ^ j.val) =
        ∑ j : Fin r, b j * μ ^ (2 ^ j.val) * t ^ (2 ^ (nextIdx j).val) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_pow, ← pow_mul, show 2 * 2 ^ j.val = 2 ^ (j.val + 1) by rw [pow_succ'],
          hpow_next j t]
        ring
    have hsq_sum : ∑ j : Fin r, b j * (μ * t ^ 2) ^ (2 ^ j.val) =
        ∑ k : Fin r, b (prevIdx k) * μ ^ (2 ^ (prevIdx k).val) * t ^ (2 ^ k.val) :=
      hstep.trans <| Fintype.sum_equiv prevEquiv.symm _ _ fun j ↦ by
        have hj : prevIdx (nextIdx j) = j := prevEquiv.right_inv j
        change b j * μ ^ (2 ^ j.val) * t ^ (2 ^ (nextIdx j).val) =
          b (prevIdx (nextIdx j)) * μ ^ (2 ^ (prevIdx (nextIdx j)).val) * t ^ (2 ^ (nextIdx j).val)
        rw [hj]
    rw [hsq_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [D]
    rw [mul_pow, mul_pow]
    ring
  set i₁ := nextIdx i₀
  have hi₁_ne : i₁ ≠ i₀ := fun heq_i ↦ by
    have hval := congrArg Fin.val heq_i
    dsimp only [i₁, nextIdx] at hval
    by_cases h1 : i₀.val + 1 = r
    · rw [h1, Nat.mod_self] at hval
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i₀.val + 1 < r)] at hval
      omega
  have hprev_i₁ : prevIdx i₁ = i₀ := prevEquiv.right_inv i₀
  have hex_pair : ∃ a μ : F, μ ≠ 0 ∧ D i₀ a μ ≠ 0 ∧ D i₁ a μ ≠ 0 := by
    by_cases hbi₁ : b i₁ = 0
    · let Q : Polynomial F := Polynomial.C (c₁ i₁) +
        Polynomial.C (c₂ i₁) * Polynomial.X ^ (2 ^ i₁.val) +
        Polynomial.C (b i₀) * Polynomial.X ^ (2 ^ i₀.val)
      have hQ_eval : ∀ a μ : F, D i₁ a μ = Q.eval μ := fun a μ ↦ by
        dsimp only [D, Q]
        rw [hprev_i₁, hbi₁]
        simp
      have hpow_ne : 2 ^ i₁.val ≠ 2 ^ i₀.val :=
        fun hp_eq ↦ hi₁_ne (Fin.ext (Nat.pow_right_injective (by norm_num : 1 < 2) hp_eq))
      have hQ_coeff : Q.coeff (2 ^ i₀.val) = b i₀ := by
        dsimp only [Q]
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
          Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
          ite_eq_right (pow_ne_zero i₀.val (by norm_num)), ite_eq_right hpow_ne.symm,
          ite_eq_left rfl, zero_add, zero_add]
      have hQ_ne : Q ≠ 0 := fun h0 ↦ hbi₀ (by rw [← hQ_coeff, h0, Polynomial.coeff_zero])
      have hQ_deg : Q.natDegree ≤ 2 ^ (r - 1) :=
        (Polynomial.natDegree_add_le _ _).trans (max_le
          ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans
              (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_pred_of_lt i₁.isLt)))))
          ((Polynomial.natDegree_C_mul_X_pow_le _ _).trans
            (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_pred_of_lt i₀.isLt))))
      have hdeg_lt_units : 2 ^ (r - 1) < (Finset.univ.erase (0 : F)).card := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ,
          ← Nat.card_eq_fintype_card, hcard]
        have h2ge := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 1 ≤ r - 1)
        have h2mul : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel hr1]
        omega
      obtain ⟨μ, hμ_mem, hQμ⟩ : ∃ μ ∈ (Finset.univ : Finset F).erase 0, Q.eval μ ≠ 0 := by
        by_contra hall_root
        push Not at hall_root
        have hle_r : ((Finset.univ : Finset F).erase 0).card ≤ Q.roots.card :=
          Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr fun x hx ↦
            (Polynomial.mem_roots hQ_ne).mpr (hall_root x hx))
        have hcard_r := Polynomial.card_roots' Q
        omega
      have hμ0 : μ ≠ 0 := (Finset.mem_erase.mp hμ_mem).1
      by_cases hD0 : D i₀ 0 μ = 0
      · refine ⟨1, μ, hμ0, fun hD1 ↦ ?_, by rwa [hQ_eval]⟩
        have hdiff : D i₀ 1 μ - D i₀ 0 μ = b i₀ * μ ^ (2 ^ i₀.val) := by
          dsimp only [D]
          rw [one_mul, zero_mul, zero_pow (pow_ne_zero _ (by norm_num))]
          ring
        rw [hD1, hD0, sub_self] at hdiff
        exact mul_ne_zero hbi₀ (pow_ne_zero _ hμ0) hdiff.symm
      · exact ⟨0, μ, hμ0, hD0, by rwa [hQ_eval]⟩
    · have hbad_le : ∀ k : Fin r, b k ≠ 0 →
          (Finset.univ.filter fun a : F ↦ D k a 1 = 0).card ≤ 1 := fun k hbk ↦ by
        refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ ↦ ?_
        have h := (Finset.mem_filter.mp ha₁).2.trans (Finset.mem_filter.mp ha₂).2.symm
        simp only [D, mul_one, one_pow] at h
        have ha : a₁ ^ (2 ^ k.val) = a₂ ^ (2 ^ k.val) :=
          mul_left_cancel₀ hbk (by linear_combination h)
        have hChar2 : CharP F 2 := hchar ▸ inferInstance
        have hFact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hsub_pow : (a₁ - a₂) ^ (2 ^ k.val) = 0 := by
          rw [sub_pow_char_pow a₁ a₂ k.val, sub_eq_zero.mpr ha]
        exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub_pow)
      let bad0 : Finset F := Finset.univ.filter fun a : F ↦ D i₀ a 1 = 0
      let bad1 : Finset F := Finset.univ.filter fun a : F ↦ D i₁ a 1 = 0
      have hcard4 : 4 ≤ (Finset.univ : Finset F).card := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
        exact Nat.pow_le_pow_right (by norm_num : 0 < 2) hr2
      have hle0 : bad0.card ≤ 1 := hbad_le i₀ hbi₀
      have hle1 : bad1.card ≤ 1 := hbad_le i₁ hbi₁
      have hunion_le : (bad0 ∪ bad1).card ≤ 2 := (Finset.card_union_le bad0 bad1).trans (by omega)
      obtain ⟨a, _, ha_not⟩ : ∃ a ∈ (Finset.univ : Finset F), a ∉ bad0 ∪ bad1 := by
        by_contra hall_a
        push Not at hall_a
        rw [Finset.eq_univ_iff_forall.mpr fun a ↦ hall_a a (Finset.mem_univ a)] at hunion_le
        omega
      exact ⟨a, 1, one_ne_zero,
        fun h0 ↦ ha_not (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h0⟩)),
        fun h1 ↦ ha_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h1⟩))⟩
  obtain ⟨a, μ, hμ0, hDi₀, hDi₁⟩ := hex_pair
  obtain ⟨K', hK'2, hK'lin⟩ := hslice a μ hμ0
  have hK'_in_F2 : ∀ c ∈ K', c ^ 2 = c := fun c hc ↦ by
    have hcoeff_eq : (fun k : Fin r ↦ D k a μ * c ^ (2 ^ k.val)) =
        (fun k : Fin r ↦ c * D k a μ) := by
      refine linearized_coeffs_unique hr1 hcard_rc ?_
      have hpoly_eq : ∀ t : F, ∑ k : Fin r, (D k a μ * c ^ (2 ^ k.val)) * t ^ (2 ^ k.val) =
          ∑ k : Fin r, (c * D k a μ) * t ^ (2 ^ k.val) := fun t ↦ by
        have hL : φ₁ (c * t) + φ₂ (c * t * μ) + β (a * μ * (c * t)) + β (μ * (c * t) ^ 2) =
            ∑ k : Fin r, (D k a μ * c ^ (2 ^ k.val)) * t ^ (2 ^ k.val) := by
          rw [hψ_expand a μ (c * t)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow]
          ring
        have hR : c * (φ₁ t + φ₂ (t * μ) + β (a * μ * t) + β (μ * t ^ 2)) =
            ∑ k : Fin r, (c * D k a μ) * t ^ (2 ^ k.val) := by
          rw [hψ_expand a μ t, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [← hL, ← hR]
        exact hK'lin c hc t
      simpa [hchar] using hpoly_eq
    have hci₀ := mul_left_cancel₀ hDi₀ ((congr_fun hcoeff_eq i₀).trans (mul_comm c (D i₀ a μ)))
    have hci₁ := mul_left_cancel₀ hDi₁ ((congr_fun hcoeff_eq i₁).trans (mul_comm c (D i₁ a μ)))
    by_cases hwrap : i₀.val + 1 = r
    · calc c ^ 2 = (c ^ (2 ^ i₀.val)) ^ 2 := by rw [hci₀]
        _ = c ^ (2 ^ r) := by rw [← pow_mul, ← pow_succ, hwrap]
        _ = c := hpow_card c
    · have hi₁_val : i₁.val = i₀.val + 1 := Nat.mod_eq_of_lt (by omega : i₀.val + 1 < r)
      calc c ^ 2 = (c ^ (2 ^ i₀.val)) ^ 2 := by rw [hci₀]
        _ = c ^ (2 ^ i₁.val) := by rw [← pow_mul, ← pow_succ, hi₁_val]
        _ = c := hci₁
  have hsub01 : (K' : Set F) ⊆ {0, 1} := fun c hc ↦
    (mul_eq_zero.mp (show c * (c - 1) = 0 by linear_combination hK'_in_F2 c hc)).imp id
      sub_eq_zero.mp
  have hnc_le : (K' : Set F).ncard ≤ 2 :=
    (Set.ncard_le_ncard hsub01 (Set.toFinite _)).trans
      ((Set.ncard_insert_le (0 : F) {1}).trans (by rw [Set.ncard_singleton]))
  rw [← Nat.card_coe_set_eq (K' : Set F)] at hnc_le
  have hcard_le : Nat.card K' ≤ 2 := hnc_le
  omega

private theorem isCompl_span_singleton_eq_iff {F : Type u} {V : Type v} [Field F]
    [AddCommGroup V] [Module F V] {u₀ : V} (hu₀ : u₀ ≠ 0) {W : Submodule F V}
    (hCompl : IsCompl (Submodule.span F {u₀}) W) {w₁ w₂ : W} {c₁ c₂ : F} :
    (w₁ : V) + c₁ • u₀ = (w₂ : V) + c₂ • u₀ ↔ w₁ = w₂ ∧ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hw, hc⟩ ↦ by rw [hw, hc]⟩
  have hsub : (c₁ - c₂) • u₀ = (w₂ : V) - (w₁ : V) := (sub_smul c₁ c₂ u₀).trans
    (sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (c₁ • u₀), h, add_comm]))
  have hmem_inf : (c₁ - c₂) • u₀ ∈ (Submodule.span F {u₀}) ⊓ W :=
    ⟨Submodule.smul_mem _ _
        (Submodule.mem_span_singleton_self u₀), hsub ▸ W.sub_mem w₂.property w₁.property⟩
  rw [hCompl.inf_eq_bot, Submodule.mem_bot] at hmem_inf
  have hc_eq : c₁ = c₂ := sub_eq_zero.mp ((smul_eq_zero.mp hmem_inf).resolve_right hu₀)
  subst hc_eq
  exact ⟨Subtype.ext (add_right_cancel h), rfl⟩

private theorem exists_graph_of_notMem_affineDirectionSet {F : Type u} {V : Type v} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S : Set V} (h0 : (0 : V) ∈ S)
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1)) {u₀ : V} (hu₀ : u₀ ≠ 0)
    (hP₀ : Projectivization.mk F u₀ hu₀ ∉ Projectivization.affineDirectionSet F S)
    {W : Submodule F V} (hCompl : IsCompl (Submodule.span F {u₀}) W) :
    ∃ g : W → F, g 0 = 0 ∧ ∀ x : V, x ∈ S ↔ ∃ w : W, (w : V) + g w • u₀ = x := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  have hfinW : Finite W := Module.finite_of_finite F
  have hex_decomp : ∀ x : V, ∃ (w : W) (c : F), (w : V) + c • u₀ = x := fun x ↦ by
    have htop : x ∈ (⊤ : Submodule F V) := trivial
    rw [← hCompl.sup_eq_top, Submodule.mem_sup] at htop
    obtain ⟨_, hy, w, hw, hyw⟩ := htop
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨⟨w, hw⟩, c, by rw [add_comm, hyw]⟩
  choose wOf cOf hwc using hex_decomp
  let πS : S → W := fun s ↦ wOf s.val
  have hπS_inj : Function.Injective πS := fun s₁ s₂ h ↦ by
    apply Subtype.ext
    by_contra hne
    have h1 : (πS s₂ : V) + cOf s₁.val • u₀ = s₁.val := h ▸ hwc s₁.val
    have h2 : (πS s₂ : V) + cOf s₂.val • u₀ = s₂.val := hwc s₂.val
    have hdiff : s₁.val - s₂.val = (cOf s₁.val - cOf s₂.val) • u₀ := by
      calc s₁.val - s₂.val = ((πS s₂ : V) + cOf s₁.val • u₀) - ((πS s₂ : V) + cOf s₂.val • u₀) :=
            congrArg₂ Sub.sub h1.symm h2.symm
        _ = (cOf s₁.val - cOf s₂.val) • u₀ := by
            rw [sub_smul]
            abel
    have hsub_ne : s₁.val - s₂.val ≠ 0 := sub_ne_zero.mpr hne
    have hc_ne : cOf s₁.val - cOf s₂.val ≠ 0 := fun hc0 ↦ hsub_ne (by rw [hdiff, hc0, zero_smul])
    exact hP₀ ⟨s₁.val, s₁.property, s₂.val, s₂.property, hsub_ne,
      (Projectivization.mk_eq_mk_iff F (s₁.val - s₂.val) u₀ hsub_ne hu₀).mpr
        ⟨Units.mk0 (cOf s₁.val - cOf s₂.val) hc_ne, by simpa [Units.smul_def] using hdiff.symm⟩⟩
  have hdim_W : Module.finrank F W = Module.finrank F V - 1 := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hCompl
    have h1 : Module.finrank F (Submodule.span F {u₀}) = 1 := finrank_span_singleton hu₀
    omega
  let instFinS : Fintype S := Fintype.ofFinite S
  let instFinW : Fintype W := Fintype.ofFinite W
  have hcard_eq : Fintype.card S = Fintype.card W := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq S, hS,
      Module.natCard_eq_pow_finrank (K := F) (V := W), hdim_W]
  let eSW : S ≃ W := Equiv.ofBijective πS
    ((Fintype.bijective_iff_injective_and_card πS).mpr ⟨hπS_inj, hcard_eq⟩)
  let g : W → F := fun w ↦ cOf (eSW.symm w).val
  have hg_mem : ∀ w : W, (w : V) + g w • u₀ ∈ S := fun w ↦ by
    set s := eSW.symm w
    have hws : πS s = w := eSW.apply_symm_apply w
    have h1 : (πS s : V) + g w • u₀ = s.val := hwc s.val
    exact (hws ▸ h1) ▸ s.property
  have hiff : ∀ x : V, x ∈ S ↔ ∃ w : W, (w : V) + g w • u₀ = x := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun ⟨w, hw⟩ ↦ hw ▸ hg_mem w⟩
    set s : S := ⟨x, hx⟩
    have hs_eq : eSW.symm (πS s) = s := eSW.symm_apply_apply s
    refine ⟨πS s, ?_⟩
    dsimp only [g]
    exact hs_eq.symm ▸ hwc s.val
  have hg0 : g 0 = 0 := by
    obtain ⟨w, hw⟩ := (hiff 0).mp h0
    have hz : (w : V) + g w • u₀ = ((0 : W) : V) + (0 : F) • u₀ := by simpa using hw
    obtain ⟨hw0, hgw0⟩ := (isCompl_span_singleton_eq_iff hu₀ hCompl).mp hz
    exact hw0 ▸ hgw0
  exact ⟨g, hg0, hiff⟩

private theorem slice_subfield_linear_of_graph {F : Type u} {V : Type v} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {S : Set V} {u₀ : V} (hu₀ : u₀ ≠ 0) {W : Submodule F V}
    (hCompl : IsCompl (Submodule.span F {u₀}) W) {g : W → F}
    (hgS : ∀ x : V, x ∈ S ↔ ∃ w : W, (w : V) + g w • u₀ = x) {e : ℕ}
    (hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard)
    (hs2 : 2 < ringChar F ^ e) (w₀ v : W) (hv : v ≠ 0) :
    ∃ (e' : ℕ) (K' : Subfield F), e ≤ e' ∧ Nat.card K' = ringChar F ^ e' ∧
      FiniteField.IsSubfieldLinearGraph K' (fun t : F ↦ g (w₀ + t • v) - g w₀) := by
  classical
  let f : F → F := fun t ↦ g (w₀ + t • v)
  have hvm_ne : ∀ m : F, (v : V) + m • u₀ ≠ 0 := fun m h0 ↦
    hv ((isCompl_span_singleton_eq_iff hu₀ hCompl).mp
      (show (v : V) + m • u₀ = ((0 : W) : V) + (0 : F) • u₀ by simpa using h0)).1
  let dirOf : F → ℙ F V := fun m ↦ Projectivization.mk F ((v : V) + m • u₀) (hvm_ne m)
  have hdir_mem : ∀ m ∈ FiniteField.directionSet f,
      dirOf m ∈ Projectivization.affineDirectionSet F S := fun m hm ↦ by
    obtain ⟨t₁, t₂, ht_ne, hm_eq⟩ := FiniteField.mem_directionSet_iff_exists_eq.mp hm
    have hft : f t₁ - f t₂ = m * (t₁ - t₂) := by linear_combination hm_eq
    set x₁ : V := ((w₀ + t₁ • v : W) : V) + f t₁ • u₀
    set x₂ : V := ((w₀ + t₂ • v : W) : V) + f t₂ • u₀
    have hsub_t : t₁ - t₂ ≠ 0 := sub_ne_zero.mpr ht_ne
    have hx_diff : x₁ - x₂ = (t₁ - t₂) • ((v : V) + m • u₀) := by
      dsimp only [x₁, x₂]
      push_cast
      have h1 : (w₀ : V) + t₁ • (v : V) + f t₁ • u₀ - ((w₀ : V) + t₂ • (v : V) + f t₂ • u₀) =
          (t₁ - t₂) • (v : V) + (f t₁ - f t₂) • u₀ := by
        rw [sub_smul, sub_smul]
        abel
      rw [h1, hft, mul_comm m (t₁ - t₂), ← smul_smul, smul_add]
    have hx_ne : x₁ - x₂ ≠ 0 := hx_diff ▸ smul_ne_zero hsub_t (hvm_ne m)
    exact ⟨x₁, (hgS x₁).mpr ⟨w₀ + t₁ • v, rfl⟩, x₂, (hgS x₂).mpr ⟨w₀ + t₂ • v, rfl⟩, hx_ne,
      (Projectivization.mk_eq_mk_iff F (x₁ - x₂) ((v : V) + m • u₀) hx_ne (hvm_ne m)).mpr
        ⟨Units.mk0 (t₁ - t₂) hsub_t, by simpa [Units.smul_def] using hx_diff.symm⟩⟩
  have hcount_eq : ∀ m c : F, FiniteField.lineIntersectionCount f m c =
      (S ∩ {x : V | x - ((w₀ : V) + c • u₀) ∈ (dirOf m).submodule}).ncard := fun m c ↦ by
    rw [FiniteField.lineIntersectionCount_def]
    refine Set.ncard_congr (fun t _ ↦ ((w₀ + t • v : W) : V) + f t • u₀) ?_ ?_ ?_
    · intro t ht
      simp only [Set.mem_ofPred_eq] at ht
      refine ⟨(hgS _).mpr ⟨w₀ + t • v, rfl⟩, ?_⟩
      change ((w₀ + t • v : W) : V) + f t • u₀ - ((w₀ : V) + c • u₀) ∈ (dirOf m).submodule
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton]
      have hfc : f t - c = t * m := by linear_combination ht
      refine ⟨t, ?_⟩
      push_cast
      calc t • ((v : V) + m • u₀) = t • (v : V) + (f t - c) • u₀ := by
            rw [smul_add, ← mul_smul, hfc]
        _ = (w₀ : V) + t • (v : V) + f t • u₀ - ((w₀ : V) + c • u₀) := by
            rw [sub_smul]
            abel
    · intro t₁ t₂ _ _ h
      obtain ⟨hw_eq, _⟩ := (isCompl_span_singleton_eq_iff hu₀ hCompl).mp h
      have hsub0 : (t₁ - t₂) • v = 0 := by rw [sub_smul, add_left_cancel hw_eq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hv)
    · rintro x ⟨hxS, hxL⟩
      obtain ⟨w, rfl⟩ := (hgS x).mp hxS
      change (w : V) + g w • u₀ - ((w₀ : V) + c • u₀) ∈ (dirOf m).submodule at hxL
      rw [Projectivization.submodule_mk, Submodule.mem_span_singleton] at hxL
      obtain ⟨t, ht⟩ := hxL
      have hdecomp : ((w₀ + t • v : W) : V) + (c + t * m) • u₀ = (w : V) + g w • u₀ := by
        push_cast
        calc (w₀ : V) + t • (v : V) + (c + t * m) • u₀
            = ((w₀ : V) + c • u₀) + t • ((v : V) + m • u₀) := by
                rw [add_smul, smul_add, mul_smul]
                abel
          _ = (w : V) + g w • u₀ := by rw [ht, add_sub_cancel]
      obtain ⟨rfl, hgw⟩ := (isCompl_span_singleton_eq_iff hu₀ hCompl).mp hdecomp.symm
      exact ⟨t, by simp only [Set.mem_ofPred_eq, f]
                   linear_combination hgw, rfl⟩
  have hmult_f : FiniteField.HasLineMultiplicityDvd (ringChar F ^ e) f := fun m hm c ↦
    hcount_eq m c ▸ hdvd (dirOf m) (hdir_mem m hm) ((w₀ : V) + c • u₀)
  let hshift : F → F := fun t ↦ f t - f 0
  have hmult_h : FiniteField.HasLineMultiplicityDvd (ringChar F ^ e) hshift := by
    simpa [hshift, sub_eq_add_neg] using (FiniteField.hasLineMultiplicityDvd_affine
      (a := (1 : F)) one_ne_zero 0 (-f 0) (s := ringChar F ^ e) (f := f)).mpr hmult_f
  obtain ⟨e', he'_max, _⟩ := FiniteField.existsUnique_isMaxDirectionPrimePow hshift
  have he_le : e ≤ e' := (FiniteField.isMaxDirectionPrimePow_iff.mp he'_max).2 e hmult_h
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  obtain ⟨K', hK'card, hK'lin⟩ := FiniteField.isSubfieldLinearGraph_of_two_lt_maxDirectionPrimePow
    he'_max (lt_of_lt_of_le hs2 (Nat.pow_le_pow_right hp.pos he_le)) (by simp [hshift, f])
  exact ⟨e', K', he_le, hK'card, by simpa [hshift, f] using hK'lin⟩

private theorem graph_additive_of_slice_subfield_linear {F : Type u} {V : Type v} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] {S : Set V} {u₀ : V} (hu₀ : u₀ ≠ 0)
    {W : Submodule F V} (hCompl : IsCompl (Submodule.span F {u₀}) W) {g : W → F} (hg0 : g 0 = 0)
    (hgS : ∀ x : V, x ∈ S ↔ ∃ w : W, (w : V) + g w • u₀ = x) {e : ℕ}
    (hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard)
    (hs2 : 2 < ringChar F ^ e) : ∀ w₁ w₂ : W, g (w₁ + w₂) = g w₁ + g w₂ := by
  have hshift_add : ∀ (w₀ v : W) (x y : F),
      g (w₀ + (x + y) • v) - g w₀ = (g (w₀ + x • v) - g w₀) + (g (w₀ + y • v) - g w₀) :=
    fun w₀ v x y ↦ by
      by_cases hv : v = 0
      · subst hv
        simp
      · obtain ⟨_, _, _, _, hlin⟩ :=
          slice_subfield_linear_of_graph hu₀ hCompl hgS hdvd hs2 w₀ v hv
        exact hlin.1 x y
  have hzero_add : ∀ (v : W) (x y : F), g ((x + y) • v) = g (x • v) + g (y • v) := fun v x y ↦ by
    simpa [hg0] using hshift_add 0 v x y
  intro w₁ w₂
  by_cases hw₁ : w₁ = 0
  · subst hw₁
    rw [zero_add, hg0, zero_add]
  · by_cases hdep : ∃ c : F, w₂ = c • w₁
    · obtain ⟨c, rfl⟩ := hdep
      rw [show w₁ + c • w₁ = ((1 : F) + c) • w₁ by rw [add_smul, one_smul],
        hzero_add w₁ 1 c, one_smul]
    · push Not at hdep
      have hcomb_ne : ∀ y : F, w₁ + y • w₂ ≠ 0 := fun y hy0 ↦ by
        by_cases hy : y = 0
        · exact hw₁ (by simpa [hy] using hy0)
        · exact hdep (-y⁻¹) <| by
            calc w₂ = y⁻¹ • (y • w₂) := (inv_smul_smul₀ hy w₂).symm
              _ = y⁻¹ • (-w₁) := by rw [eq_neg_of_add_eq_zero_right hy0]
              _ = (-y⁻¹) • w₁ := by rw [smul_neg, neg_smul]
      let B : F → F → F := fun x y ↦ g (x • w₁ + y • w₂) - g (x • w₁) - g (y • w₂)
      have hBx_add : ∀ x₁ x₂ y : F, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y ↦ by
        dsimp only [B]
        have hs := hshift_add (y • w₂) w₁ x₁ x₂
        rw [add_comm (y • w₂) ((x₁ + x₂) • w₁), add_comm (y • w₂) (x₁ • w₁),
          add_comm (y • w₂) (x₂ • w₁)] at hs
        linear_combination hs - hzero_add w₁ x₁ x₂
      have hBy_add : ∀ x y₁ y₂ : F, B x (y₁ + y₂) = B x y₁ + B x y₂ := fun x y₁ y₂ ↦ by
        dsimp only [B]
        linear_combination hshift_add (x • w₁) w₂ y₁ y₂ - hzero_add w₂ y₁ y₂
      have hB_alt : ∀ t₁ t₂ y : F, B t₁ (t₂ * y) + B t₂ (t₁ * y) = 0 := fun t₁ t₂ y ↦ by
        have hd : B (t₁ + t₂) ((t₁ + t₂) * y) = B t₁ (t₁ * y) + B t₂ (t₂ * y) := by
          dsimp only [B]
          have hvec : ∀ t : F, t • w₁ + (t * y) • w₂ = t • (w₁ + y • w₂) := fun t ↦ by
            rw [smul_add, smul_smul]
          rw [hvec (t₁ + t₂), hvec t₁, hvec t₂, hzero_add (w₁ + y • w₂) t₁ t₂,
            hzero_add w₁ t₁ t₂, add_mul, hzero_add w₂ (t₁ * y) (t₂ * y)]
          ring
        rw [add_mul, hBx_add t₁ t₂ (t₁ * y + t₂ * y), hBy_add t₁ (t₁ * y) (t₂ * y),
          hBy_add t₂ (t₁ * y) (t₂ * y)] at hd
        linear_combination hd
      by_cases hp2 : (2 : F) = 0
      · have hp_prime : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
        have hneg_eq : ∀ z : F, -z = z := fun z ↦
          neg_eq_iff_add_eq_zero.mpr ((two_mul z).symm.trans (by rw [hp2, zero_mul]))
        have hB_prod : ∀ x y : F, B x y = B 1 (x * y) := fun x y ↦ by
          have ha := hB_alt x 1 y
          rw [one_mul] at ha
          exact (eq_neg_of_add_eq_zero_left ha).trans (hneg_eq _)
        have hchar2 : ringChar F = 2 :=
          ((Nat.dvd_prime Nat.prime_two).mp
            ((CharP.cast_eq_zero_iff F (ringChar F) 2).mp (by simpa using hp2))).resolve_left
            hp_prime.ne_one
        obtain ⟨r, _, hcard_rc⟩ := exists_natCard_eq_ringChar_pow F
        have hcard2 : Nat.card F = 2 ^ r := hchar2 ▸ hcard_rc
        obtain ⟨e₀, K₀, he_le₀, hK₀_card, _⟩ :=
          slice_subfield_linear_of_graph hu₀ hCompl hgS hdvd hs2 0 w₁ hw₁
        have hK₀_le_F : Nat.card K₀ ≤ Nat.card F :=
          Nat.card_le_card_of_injective K₀.subtype K₀.subtype_injective
        have hr2 : 2 ≤ r := by
          have hgt2 : 2 < 2 ^ r := by
            calc 2 < ringChar F ^ e := hs2
              _ ≤ ringChar F ^ e₀ := Nat.pow_le_pow_right hp_prime.pos he_le₀
              _ = Nat.card K₀ := hK₀_card.symm
              _ ≤ Nat.card F := hK₀_le_F
              _ = 2 ^ r := hcard2
          by_contra hlt2
          have hpow_le := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : r ≤ 1)
          omega
        let φ₁ : F →+ F := ⟨⟨fun x ↦ g (x • w₁), by rw [zero_smul, hg0]⟩, hzero_add w₁⟩
        let φ₂ : F →+ F := ⟨⟨fun y ↦ g (y • w₂), by rw [zero_smul, hg0]⟩, hzero_add w₂⟩
        let β : F →+ F := ⟨⟨fun z ↦ B 1 z, by simp [B, hg0]⟩, hBy_add 1⟩
        have hslice_eq : ∀ a μ t : F, g (a • w₁ + t • (w₁ + μ • w₂)) - g (a • w₁) =
            φ₁ t + φ₂ (t * μ) + β (a * μ * t) + β (μ * t ^ 2) := fun a μ t ↦ by
          have hvec : a • w₁ + t • (w₁ + μ • w₂) = (a + t) • w₁ + (t * μ) • w₂ := by
            rw [add_smul, smul_add, smul_smul]
            abel
          have hB_exp : g ((a + t) • w₁ + (t * μ) • w₂) =
              g ((a + t) • w₁) + g ((t * μ) • w₂) + β ((a + t) * (t * μ)) := by
            have hb_def : B (a + t) (t * μ) =
                g ((a + t) • w₁ + (t * μ) • w₂) - g ((a + t) • w₁) - g ((t * μ) • w₂) := rfl
            have hb_p : B (a + t) (t * μ) = β ((a + t) * (t * μ)) := hB_prod (a + t) (t * μ)
            linear_combination -hb_def + hb_p
          have hsplit : (a + t) * (t * μ) = a * μ * t + μ * t ^ 2 := by ring
          rw [hvec, hB_exp, hzero_add w₁ a t, hsplit, β.map_add]
          dsimp only [φ₁, φ₂, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
          ring
        have hslice_hyp : ∀ (a μ : F), μ ≠ 0 → ∃ K' : Subfield F, 2 < Nat.card K' ∧
            ∀ c ∈ K', ∀ t : F,
              φ₁ (c * t) + φ₂ (c * t * μ) + β (a * μ * (c * t)) + β (μ * (c * t) ^ 2) =
                c * (φ₁ t + φ₂ (t * μ) + β (a * μ * t) + β (μ * t ^ 2)) := fun a μ _ ↦ by
          obtain ⟨e', K', he_le', hK'card, hK'lin⟩ :=
            slice_subfield_linear_of_graph hu₀ hCompl hgS hdvd hs2 (a • w₁) (w₁ + μ • w₂)
              (hcomb_ne μ)
          refine ⟨K', hK'card ▸ lt_of_lt_of_le hs2 (Nat.pow_le_pow_right hp_prime.pos he_le'),
            fun c hc t ↦ ?_⟩
          have hl := hK'lin.2 c hc t
          dsimp only at hl
          rwa [hslice_eq a μ (c * t), hslice_eq a μ t] at hl
        have hB11 : B 1 1 = 0 :=
          char_two_bilinear_defect_eq_zero hr2 hcard2 hchar2 φ₁ φ₂ β hslice_hyp
        simp only [B, one_smul] at hB11
        linear_combination hB11
      · have ha11 := hB_alt 1 1 1
        simp only [mul_one] at ha11
        have hB11 : B 1 1 = 0 :=
          (mul_eq_zero.mp (show (2 : F) * B 1 1 = 0 by linear_combination ha11)).resolve_left hp2
        simp only [B, one_smul] at hB11
        linear_combination hB11

/-- **Origin-containing subfield-submodule theorem**: when `(0 : V) ∈ S` and `2 < ringChar F ^ e`,
`S` is an `AddSubgroup V` whose `scalarStabilizerSubfield` has cardinality `ringChar F ^ e`. -/
theorem exists_addSubgroup_stabilizer_of_zero_mem {F : Type u} {V : Type v} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 2 ≤ Module.finrank F V) {S : Set V}
    (h0 : (0 : V) ∈ S) (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hnotUniv : ∃ P₀ : ℙ F V, P₀ ∉ Projectivization.affineDirectionSet F S) {e : ℕ}
    (hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard)
    (hmax : ∀ e' : ℕ, (∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e' ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard) → e' ≤ e)
    (hs2 : 2 < ringChar F ^ e) : ∃ H : AddSubgroup V, (H : Set V) = S ∧
      Nat.card (scalarStabilizerSubfield F H) = ringChar F ^ e := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  set p := ringChar F
  have hp : p.Prime := CharP.char_is_prime F p
  obtain ⟨P₀, hP₀⟩ := hnotUniv
  induction P₀ using Projectivization.ind with | h u₀ hu₀ =>
  obtain ⟨W, hCompl⟩ := Submodule.exists_isCompl (Submodule.span F {u₀})
  obtain ⟨g, hg0, hgS⟩ := exists_graph_of_notMem_affineDirectionSet h0 hS hu₀ hP₀ hCompl
  have hg_add : ∀ w₁ w₂ : W, g (w₁ + w₂) = g w₁ + g w₂ :=
    graph_additive_of_slice_subfield_linear hu₀ hCompl hg0 hgS hdvd hs2
  let gHom : W →+ F := ⟨⟨g, hg0⟩, hg_add⟩
  let H : AddSubgroup V :=
    { carrier := S, zero_mem' := h0,
      add_mem' := fun {x₁ x₂} hx₁ hx₂ ↦ by
        obtain ⟨w₁, rfl⟩ := (hgS x₁).mp hx₁
        obtain ⟨w₂, rfl⟩ := (hgS x₂).mp hx₂
        refine (hgS _).mpr ⟨w₁ + w₂, ?_⟩
        rw [hg_add w₁ w₂, add_smul]
        push_cast
        abel,
      neg_mem' := fun {x} hx ↦ by
        obtain ⟨w, rfl⟩ := (hgS x).mp hx
        refine (hgS _).mpr ⟨-w, ?_⟩
        have hg_neg : g (-w) = -g w := gHom.map_neg w
        rw [hg_neg, neg_smul]
        push_cast
        abel }
  set L := scalarStabilizerSubfield F H
  have hmem_L_iff : ∀ c : F, c ∈ L ↔ ∀ w : W, g (c • w) = c * g w := fun c ↦ by
    rw [mem_scalarStabilizerSubfield]
    refine ⟨fun hcL w ↦ ?_, fun hcg x hx ↦ ?_⟩
    · obtain ⟨w', hw'⟩ := (hgS _).mp (hcL _ ((hgS _).mpr ⟨w, rfl⟩))
      have h1 : (w' : V) + g w' • u₀ = ((c • w : W) : V) + (c * g w) • u₀ := by
        rw [hw', smul_add, smul_smul]
        rfl
      obtain ⟨hw_eq, hgw'⟩ := (isCompl_span_singleton_eq_iff hu₀ hCompl).mp h1
      exact hw_eq ▸ hgw'
    · obtain ⟨w, rfl⟩ := (hgS x).mp hx
      refine (hgS _).mpr ⟨c • w, ?_⟩
      rw [hcg w, smul_add, smul_smul]
      rfl
  have hfinL : Finite L := Subtype.finite
  have hCharL : CharP L p := (RingHom.charP_iff_charP L.subtype p).mpr inferInstance
  have hrcL : ringChar L = p := ringChar.eq L p
  obtain ⟨t, _, hcardL_rc⟩ := exists_natCard_eq_ringChar_pow L
  rw [hrcL] at hcardL_rc
  have ht_dvd_lines : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      p ^ t ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard := fun P hP v ↦ by
    by_cases hne : (S ∩ {w : V | w - v ∈ P.submodule}).Nonempty
    · obtain ⟨x₀, hx₀S, hx₀P⟩ := hne
      let IP : Submodule L V :=
        { carrier := S ∩ (P.submodule : Set V), zero_mem' := ⟨h0, P.submodule.zero_mem⟩,
          add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦
            ⟨H.add_mem hy₁.1 hy₂.1, P.submodule.add_mem hy₁.2 hy₂.2⟩,
          smul_mem' := fun c y hy ↦ ⟨c.property y hy.1, P.submodule.smul_mem c.val hy.2⟩ }
      have hbij : (S ∩ {w : V | w - v ∈ P.submodule}).ncard = (IP : Set V).ncard := by
        refine Set.ncard_congr (fun w _ ↦ w - x₀) ?_ (fun _ _ _ _ h ↦ sub_left_injective h) ?_
        · rintro w ⟨hwS, hwP⟩
          refine ⟨H.sub_mem hwS hx₀S, ?_⟩
          have hsub_P := P.submodule.sub_mem hwP hx₀P
          rwa [sub_sub_sub_cancel_right] at hsub_P
        · rintro z ⟨hzS, hzP⟩
          refine ⟨z + x₀, ⟨H.add_mem hzS hx₀S, ?_⟩, add_sub_cancel_right z x₀⟩
          change (z + x₀) - v ∈ P.submodule
          rw [add_sub_assoc]
          exact P.submodule.add_mem hzP hx₀P
      have hfinIP : Finite IP := Subtype.finite
      have hfdIP : FiniteDimensional L IP := Module.Finite.of_finite
      have hcard_IP : (IP : Set V).ncard = p ^ (t * Module.finrank L IP) := by
        rw [← Nat.card_coe_set_eq (IP : Set V)]
        change Nat.card IP = p ^ (t * Module.finrank L IP)
        rw [Module.natCard_eq_pow_finrank (K := L) (V := IP), hcardL_rc, ← pow_mul]
      obtain ⟨u₁, hu₁S, u₂, hu₂S, hu_ne, hmkP⟩ := Projectivization.mem_affineDirectionSet_iff.mp hP
      have hu_in_IP : u₁ - u₂ ∈ IP := by
        refine ⟨H.sub_mem hu₁S hu₂S, ?_⟩
        rw [← hmkP, Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self (u₁ - u₂)
      have hnt_IP : Nontrivial IP :=
        ⟨⟨0, ⟨u₁ - u₂, hu_in_IP⟩, fun h ↦ hu_ne (congrArg Subtype.val h).symm⟩⟩
      rw [hbij, hcard_IP]
      exact pow_dvd_pow p (Nat.le_mul_of_pos_right t Module.finrank_pos)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]
      exact dvd_zero _
  have ht_le_e : t ≤ e := hmax t ht_dvd_lines
  have hdim_W_pos : 1 ≤ Module.finrank F W := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hCompl
    have h1 : Module.finrank F (Submodule.span F {u₀}) = 1 := finrank_span_singleton hu₀
    omega
  obtain ⟨w₀, hw₀_ne, hctrl⟩ := exists_slice_controlling_scalar_homogeneity hdim_W_pos gHom
  obtain ⟨e', K', he_le_e', hK'card, hK'lin⟩ :=
    slice_subfield_linear_of_graph hu₀ hCompl hgS hdvd hs2 0 w₀ hw₀_ne
  have hK'_le_L : K' ≤ L := fun c hc ↦
    (hmem_L_iff c).mpr (hctrl c fun x ↦ by simpa [gHom, hg0] using hK'lin.2 c hc x)
  let incl : K' → L := fun x ↦ ⟨x.val, hK'_le_L x.property⟩
  have hK'_le_L_card : Nat.card K' ≤ Nat.card L :=
    Nat.card_le_card_of_injective incl fun _ _ h ↦ Subtype.ext (congrArg (fun z : L ↦ z.val) h)
  rw [hK'card, hcardL_rc] at hK'_le_L_card
  have he'_le_t : e' ≤ t := (Nat.pow_le_pow_iff_right hp.one_lt).mp hK'_le_L_card
  exact ⟨H, rfl, (le_antisymm ht_le_e (le_trans he_le_e' he'_le_t)) ▸ hcardL_rc⟩

/-- **Storme–Sziklai (2001, Corollary 10) / Ball (2008) Subfield-Linearity Theorem**: if
`2 ≤ Module.finrank F V`, `S.ncard = Nat.card F ^ (Module.finrank F V - 1)`, `S` omits a direction,
`e` is the maximal prime-power multiplicity exponent along `affineDirectionSet F S`, and
`2 < ringChar F ^ e`, then `S` is a `K`-affine subspace over `K : Subfield F` of size `p ^ e`. -/
theorem exists_subfield_affineSubspace_of_two_lt_primePow {F : Type u} {V : Type v} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 2 ≤ Module.finrank F V)
    {S : Set V} (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    (hnotUniv : ∃ P₀ : ℙ F V, P₀ ∉ Projectivization.affineDirectionSet F S) {e : ℕ}
    (hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard)
    (hmax : ∀ e' : ℕ, (∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e' ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard) → e' ≤ e)
    (hs2 : 2 < ringChar F ^ e) :
    ∃ (K : Subfield F) (A : AffineSubspace K V), Nat.card K = ringChar F ^ e ∧ (A : Set V) = S := by
  have hfinV : Finite V := Module.finite_of_finite F
  obtain ⟨s₀, hs₀⟩ := (Set.ncard_pos (Set.toFinite S)).mp
    (hS ▸ pow_pos Nat.card_pos (Module.finrank F V - 1))
  set S' : Set V := (fun x : V ↦ x - s₀) '' S
  have h0_mem : (0 : V) ∈ S' := ⟨s₀, hs₀, sub_self s₀⟩
  have hS'_card : S'.ncard = Nat.card F ^ (Module.finrank F V - 1) := by
    rw [Set.ncard_image_of_injective S sub_left_injective, hS]
  have hdir_eq : Projectivization.affineDirectionSet F S' =
      Projectivization.affineDirectionSet F S := by
    ext P
    simp only [Projectivization.mem_affineDirectionSet_iff, S', Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, hne, hmk⟩
      have hdiff : (u - s₀) - (w - s₀) = u - w := sub_sub_sub_cancel_right u w s₀
      exact ⟨u, hu, w, hw, hdiff ▸ hne, by simpa [hdiff] using hmk⟩
    · rintro ⟨u, hu, w, hw, hne, hmk⟩
      have hdiff : (u - s₀) - (w - s₀) = u - w := sub_sub_sub_cancel_right u w s₀
      exact ⟨u - s₀, ⟨u, hu, rfl⟩, w - s₀, ⟨w, hw, rfl⟩, hdiff.symm ▸ hne,
        by simpa [hdiff] using hmk⟩
  have hline_shift : ∀ (P : ℙ F V) (v : V), (S' ∩ {w : V | w - v ∈ P.submodule}).ncard =
      (S ∩ {w : V | w - (v + s₀) ∈ P.submodule}).ncard := fun P v ↦ by
    refine Set.ncard_congr (fun w _ ↦ w + s₀) ?_ (fun _ _ _ _ h ↦ add_right_cancel h) ?_
    · rintro _ ⟨⟨x, hxS, rfl⟩, hwP⟩
      rw [sub_add_cancel]
      refine ⟨hxS, ?_⟩
      change x - (v + s₀) ∈ P.submodule
      rw [add_comm v s₀, ← sub_sub]
      exact hwP
    · rintro x ⟨hxS, hxP⟩
      refine ⟨x - s₀, ⟨⟨x, hxS, rfl⟩, ?_⟩, sub_add_cancel x s₀⟩
      change (x - s₀) - v ∈ P.submodule
      rwa [sub_sub, add_comm s₀ v]
  have hdvd' : ∀ P ∈ Projectivization.affineDirectionSet F S', ∀ v : V,
      ringChar F ^ e ∣ (S' ∩ {w : V | w - v ∈ P.submodule}).ncard := fun P hP v ↦
    hline_shift P v ▸ hdvd P (hdir_eq ▸ hP) (v + s₀)
  have hmax' : ∀ e' : ℕ, (∀ P ∈ Projectivization.affineDirectionSet F S', ∀ v : V,
      ringChar F ^ e' ∣ (S' ∩ {w : V | w - v ∈ P.submodule}).ncard) → e' ≤ e := fun e' he' ↦
    hmax e' fun P hP v ↦ by
      rw [← sub_add_cancel v s₀, ← hline_shift P (v - s₀)]
      exact he' P (hdir_eq.symm ▸ hP) (v - s₀)
  obtain ⟨H, hHS', hL_card⟩ := exists_addSubgroup_stabilizer_of_zero_mem hn h0_mem hS'_card
    (hdir_eq ▸ hnotUniv) hdvd' hmax' hs2
  set K := scalarStabilizerSubfield F H
  set M := submoduleOfScalarStabilizer F H
  have hmem_M_iff : ∀ x : V, x ∈ S ↔ x - s₀ ∈ M := fun x ↦ by
    rw [mem_submoduleOfScalarStabilizer, ← SetLike.mem_coe, hHS']
    simp only [S', Set.mem_image]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyeq⟩ ↦ sub_left_injective hyeq ▸ hy⟩
  let A : AffineSubspace K V :=
    { carrier := S
      smul_vsub_vadd_mem' := fun c {p₁ p₂ p₃} hp₁ hp₂ hp₃ ↦ by
        rw [hmem_M_iff] at hp₁ hp₂ hp₃ ⊢
        change c • (p₁ - p₂) + p₃ - s₀ ∈ M
        rw [show c • (p₁ - p₂) + p₃ - s₀ = c • ((p₁ - s₀) - (p₂ - s₀)) + (p₃ - s₀) by
          rw [sub_sub_sub_cancel_right]
          abel]
        exact M.add_mem (M.smul_mem c (M.sub_mem hp₁ hp₂)) hp₃ }
  exact ⟨K, A, hL_card, rfl⟩

/-- Variant of `exists_subfield_affineSubspace_of_two_lt_primePow` deducing the omitted-direction
condition automatically from `2 < ringChar F ^ e`. -/
theorem exists_subfield_affineSubspace_of_primePow_dvd {F : Type u} {V : Type v} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 2 ≤ Module.finrank F V)
    {S : Set V} (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1)) {e : ℕ}
    (hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard)
    (hmax : ∀ e' : ℕ, (∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e' ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard) → e' ≤ e)
    (hs2 : 2 < ringChar F ^ e) :
    ∃ (K : Subfield F) (A : AffineSubspace K V), Nat.card K = ringChar F ^ e ∧ (A : Set V) = S :=
  exists_subfield_affineSubspace_of_two_lt_primePow hn hS
    (exists_notMem_affineDirectionSet_of_dvd (by omega) hS
      (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hs2) hdvd) hdvd hmax hs2

/-- Under the hypotheses of `exists_subfield_affineSubspace_of_two_lt_primePow`, `e` divides the
prime-field degree `h` (`Nat.card F = ringChar F ^ h`). -/
theorem exists_prime_pow_card_and_dvd_of_two_lt_primePow {F : Type u} {V : Type v} [Field F]
    [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] (hn : 2 ≤ Module.finrank F V)
    {S : Set V} (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1)) {e : ℕ}
    (hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard)
    (hmax : ∀ e' : ℕ, (∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : V,
      ringChar F ^ e' ∣ (S ∩ {w : V | w - v ∈ P.submodule}).ncard) → e' ≤ e)
    (hs2 : 2 < ringChar F ^ e) : ∃ h : ℕ, Nat.card F = ringChar F ^ h ∧ e ∣ h := by
  obtain ⟨K, _, hKcard, _⟩ := exists_subfield_affineSubspace_of_primePow_dvd hn hS hdvd hmax hs2
  obtain ⟨h, _, hcardF⟩ := exists_natCard_eq_ringChar_pow F
  have hp : (ringChar F).Prime := CharP.char_is_prime F (ringChar F)
  have hpow : (ringChar F ^ e) ^ Module.finrank K F = ringChar F ^ h := by
    rw [← hKcard, ← Module.natCard_eq_pow_finrank (K := K) (V := F), hcardF]
  rw [← pow_mul] at hpow
  exact ⟨h, hcardF, ⟨Module.finrank K F, (Nat.pow_right_injective hp.one_lt hpow).symm⟩⟩

/-- Closed ground producer over `GaloisField 2 2`: `ker fst` in `𝔽₄²` has stabilizer subfield `⊤`
and promoted submodule size `4`. -/
theorem ground_scalarStabilizerSubfield_gf4 :
    scalarStabilizerSubfield (GaloisField 2 2)
        (LinearMap.ker (LinearMap.fst (GaloisField 2 2) (GaloisField 2 2)
          (GaloisField 2 2))).toAddSubgroup = ⊤ ∧
      ((submoduleOfScalarStabilizer (GaloisField 2 2)
          (LinearMap.ker (LinearMap.fst (GaloisField 2 2) (GaloisField 2 2)
            (GaloisField 2 2))).toAddSubgroup :
        Set (GaloisField 2 2 × GaloisField 2 2)).ncard = 4) := by
  refine ⟨?_, ?_⟩
  · ext c
    simp only [mem_scalarStabilizerSubfield, Submodule.mem_toAddSubgroup, LinearMap.mem_ker,
      LinearMap.fst_apply, Subfield.mem_top, iff_true]
    intro x hx
    change c * x.1 = 0
    rw [hx, mul_zero]
  · have hset : (submoduleOfScalarStabilizer (GaloisField 2 2)
        (LinearMap.ker (LinearMap.fst (GaloisField 2 2) (GaloisField 2 2)
          (GaloisField 2 2))).toAddSubgroup : Set (GaloisField 2 2 × GaloisField 2 2)) =
        (fun y : GaloisField 2 2 ↦ ((0 : GaloisField 2 2), y)) '' Set.univ := by
      ext p
      simp only [SetLike.mem_coe, mem_submoduleOfScalarStabilizer, Submodule.mem_toAddSubgroup,
        LinearMap.mem_ker, LinearMap.fst_apply, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun hp ↦ ⟨p.2, Prod.ext hp.symm rfl⟩, fun ⟨_, hy⟩ ↦ by rw [← hy]⟩
    rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h), Set.ncard_univ]
    simpa using GaloisField.card 2 2 (by norm_num)

/-- Closed ground producer over `GaloisField 3 2`: the Frobenius graph `{(x, x ^ 3)}` in `𝔽₉²` has
proper prime stabilizer subfield `⊥` (`𝔽₃`) and promoted submodule size `9`. -/
theorem ground_proper_subfield_frobenius_gf9 :
    ∃ H : AddSubgroup (GaloisField 3 2 × GaloisField 3 2),
      scalarStabilizerSubfield (GaloisField 3 2) H = ⊥ ∧
        ((submoduleOfScalarStabilizer (GaloisField 3 2) H :
          Set (GaloisField 3 2 × GaloisField 3 2)).ncard = 9) := by
  have hchar : CharP (GaloisField 3 2) 3 := charP_of_injective_algebraMap
    (algebraMap (ZMod 3) (GaloisField 3 2)).injective 3
  let H : AddSubgroup (GaloisField 3 2 × GaloisField 3 2) :=
    { carrier := {p | p.2 = p.1 ^ 3}, zero_mem' := (zero_pow (by norm_num : 3 ≠ 0)).symm,
      add_mem' := fun {p₁ p₂} hp₁ hp₂ ↦ by
        change p₁.2 + p₂.2 = (p₁.1 + p₂.1) ^ 3
        rw [hp₁, hp₂, add_pow_char],
      neg_mem' := fun {p} hp ↦ by
        change -p.2 = (-p.1) ^ 3
        have hadd : p.1 ^ 3 + (-p.1) ^ 3 = 0 := by
          rw [← add_pow_char, add_neg_cancel]
          norm_num
        exact hp ▸ (eq_neg_of_add_eq_zero_right hadd).symm }
  refine ⟨H, le_antisymm ?_ bot_le, ?_⟩
  · intro c hc
    have hc1 : c * (1 : GaloisField 3 2) = (c * 1) ^ 3 := hc (1, 1) (one_pow 3).symm
    simp only [mul_one] at hc1
    have hfac : c * (c - 1) * (c + 1) = 0 := by linear_combination -hc1
    rcases mul_eq_zero.mp hfac with hc01 | hc_neg1
    · rcases mul_eq_zero.mp hc01 with rfl | hc_one
      · exact (⊥ : Subfield _).zero_mem
      · exact sub_eq_zero.mp hc_one ▸ (⊥ : Subfield _).one_mem
    · exact eq_neg_of_add_eq_zero_left hc_neg1 ▸ (⊥ : Subfield _).neg_mem (⊥ : Subfield _).one_mem
  · have hset : (submoduleOfScalarStabilizer (GaloisField 3 2) H :
        Set (GaloisField 3 2 × GaloisField 3 2)) =
        (fun x : GaloisField 3 2 ↦ (x, x ^ 3)) '' Set.univ := by
      ext p
      simp only [SetLike.mem_coe, mem_submoduleOfScalarStabilizer, Set.mem_image, Set.mem_univ,
        true_and]
      exact ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨x, hx⟩ ↦ hx ▸ rfl⟩
    rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Set.ncard_univ]
    simpa using GaloisField.card 3 2 (by norm_num)

/-- **Sharpness of `2 < ringChar F ^ e` (`e = 1`, `p = 2`)**: in `GaloisField 2 3 × GaloisField 2 3`
(`q = 8`), `S = {(x, x ^ 6)}` has maximal direction prime-power exponent `e = 1` (`2 ^ 1 = 2`), yet
is not an affine subspace over any subfield of `GaloisField 2 3`. -/
theorem sharpness_two_lt_primePow :
    (∀ P ∈ Projectivization.affineDirectionSet (GaloisField 2 3)
        {p : GaloisField 2 3 × GaloisField 2 3 | p.2 = p.1 ^ 6},
      ∀ v : GaloisField 2 3 × GaloisField 2 3, ringChar (GaloisField 2 3) ^ 1 ∣
        ({p : GaloisField 2 3 × GaloisField 2 3 | p.2 = p.1 ^ 6} ∩
          {w : GaloisField 2 3 × GaloisField 2 3 | w - v ∈ P.submodule}).ncard) ∧
    (∀ e' : ℕ, (∀ P ∈ Projectivization.affineDirectionSet (GaloisField 2 3)
        {p : GaloisField 2 3 × GaloisField 2 3 | p.2 = p.1 ^ 6},
      ∀ v : GaloisField 2 3 × GaloisField 2 3, ringChar (GaloisField 2 3) ^ e' ∣
        ({p : GaloisField 2 3 × GaloisField 2 3 | p.2 = p.1 ^ 6} ∩
          {w : GaloisField 2 3 × GaloisField 2 3 | w - v ∈ P.submodule}).ncard) → e' ≤ 1) ∧
    ¬ ∃ (K : Subfield (GaloisField 2 3))
        (A : AffineSubspace K (GaloisField 2 3 × GaloisField 2 3)),
        (A : Set (GaloisField 2 3 × GaloisField 2 3)) =
          {p : GaloisField 2 3 × GaloisField 2 3 | p.2 = p.1 ^ 6} := by
  classical
  set F := GaloisField 2 3
  set S : Set (F × F) := {p : F × F | p.2 = p.1 ^ 6}
  let instFinF : Fintype F := Fintype.ofFinite F
  have hchar : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have hrc : ringChar F = 2 := ringChar.eq F 2
  have hcardF : Fintype.card F = 8 :=
    Nat.card_eq_fintype_card.symm.trans (by simpa using GaloisField.card 2 3 (by norm_num))
  have hpow7 : ∀ x : F, x ≠ 0 → x ^ 7 = 1 := fun x hx ↦ mul_right_cancel₀ hx <| by
    calc x ^ 7 * x = x ^ 8 := by ring
      _ = x ^ Fintype.card F := by rw [hcardF]
      _ = 1 * x := by rw [FiniteField.pow_card, one_mul]
  have h2_zero : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hneg_eq : ∀ x : F, -x = x := fun x ↦
    neg_eq_iff_add_eq_zero.mpr ((two_mul x).symm.trans (by rw [h2_zero, zero_mul]))
  have hsq_sub : ∀ a b : F, (a - b) ^ 2 = a ^ 2 - b ^ 2 := fun a b ↦ by
    linear_combination -(a * b - b ^ 2) * h2_zero
  have hf_inj : Function.Injective (fun x : F ↦ x ^ 6) := fun x y hxy ↦ by
    dsimp only at hxy
    by_cases hx0 : x = 0
    · subst hx0
      exact (by simpa using hxy.symm : y = 0).symm
    · have hy0 : y ≠ 0 := fun hy ↦ hx0 (by simpa [hy] using hxy)
      refine mul_left_cancel₀ (pow_ne_zero 6 hx0) ?_
      rw [← pow_succ, hxy, ← pow_succ, hpow7 x hx0, hpow7 y hy0]
  have hzero_fib : ∀ m : F, m ≠ 0 → ({x : F | x ^ 6 - m * x = 0} : Set F).ncard = 2 :=
    fun m hm0 ↦ by
      let r : F := m ^ 3
      have hr0 : r ≠ 0 := pow_ne_zero 3 hm0
      have hr2 : r ^ 2 = m⁻¹ :=
        eq_inv_of_mul_eq_one_left ((by ring : (m ^ 3) ^ 2 * m = m ^ 7).trans (hpow7 m hm0))
      have hpair_eq : ({x : F | x ^ 6 - m * x = 0} : Set F) = {0, r} := by
        ext x
        simp only [Set.mem_ofPred_eq, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hx ↦ ?_, ?_⟩
        · by_cases hx0 : x = 0
          · exact Or.inl hx0
          · right
            have hmx2 : m * x ^ 2 = 1 := by linear_combination -x * hx + hpow7 x hx0
            have hx2_eq : x ^ 2 = r ^ 2 := hr2 ▸ eq_inv_of_mul_eq_one_right hmx2
            have hsub_sq : (x - r) ^ 2 = 0 := by rw [hsq_sub x r, hx2_eq, sub_self]
            exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub_sq)
        · rintro (rfl | rfl)
          · norm_num
          · have hm7 := (hpow7 m hm0).symm
            calc r ^ 6 = (r ^ 2) ^ 3 := by ring
              _ = m * m ^ 3 := by
                  rw [hr2]
                  field_simp [hm0]
                  exact hm7
      rw [hpair_eq, Set.ncard_pair hr0.symm]
  have hslope_count : ∀ (m c : F), m ≠ 0 →
      2 ∣ ({x : F | x ^ 6 - m * x = c} : Set F).ncard := fun m c hm0 ↦ by
    by_cases hc0 : c = 0
    · subst hc0
      rw [hzero_fib m hm0]
    · set T : Set F := {x : F | x ^ 6 - m * x = c}
      by_cases hT : T.Nonempty
      · obtain ⟨x₀, hx₀⟩ := hT
        let x₁ : F := x₀ + c / m
        have hx₁_ne_x₀ : x₀ ≠ x₁ := fun heq ↦ div_ne_zero hc0 hm0 (by linear_combination -heq)
        have hid : ∀ x : F, x ≠ 0 → m * x ^ 2 + c * x + 1 = x * (x ^ 6 - m * x - c) :=
          fun x hx_ne ↦ by linear_combination -(hpow7 x hx_ne) + (m * x ^ 2 + c * x) * h2_zero
        have hquad : ∀ x : F, x ∈ T ↔ x ≠ 0 ∧ m * x ^ 2 + c * x + 1 = 0 := fun x ↦ by
          simp only [T, Set.mem_ofPred_eq]
          refine ⟨fun hx ↦ ?_, fun ⟨hx_ne, hq⟩ ↦ ?_⟩
          · have hx_ne : x ≠ 0 := fun h0 ↦ hc0 (by simpa [h0] using hx.symm)
            exact ⟨hx_ne, by rw [hid x hx_ne, sub_eq_zero.mpr hx, mul_zero]⟩
          · rw [hid x hx_ne] at hq
            exact sub_eq_zero.mp ((mul_eq_zero.mp hq).resolve_left hx_ne)
        have hq₀ : m * x₀ ^ 2 + c * x₀ + 1 = 0 := ((hquad x₀).mp hx₀).2
        have hq₁ : m * x₁ ^ 2 + c * x₁ + 1 = 0 := by
          dsimp only [x₁]
          have hcm_cancel : m * (c / m) ^ 2 + c * (c / m) = 0 := by
            field_simp [hm0]
            rw [show (1 : F) + 1 = 2 by ring, h2_zero, mul_zero, mul_zero]
          linear_combination hq₀ + hcm_cancel + m * x₀ * (c / m) * h2_zero
        have hx₁_mem : x₁ ∈ T := (hquad x₁).mpr ⟨fun h0 ↦ by simp [h0] at hq₁, hq₁⟩
        have hT_eq : T = {x₀, x₁} := by
          ext x
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          refine ⟨fun hx ↦ ?_, fun h ↦ h.elim (· ▸ hx₀) (· ▸ hx₁_mem)⟩
          have hfac : (x - x₀) * (m * (x + x₀) + c) = 0 := by
            linear_combination ((hquad x).mp hx).2 - hq₀
          rcases mul_eq_zero.mp hfac with hxx₀ | hlin
          · exact Or.inl (sub_eq_zero.mp hxx₀)
          · right
            have hm_sum : m * (x + x₀) = -c := eq_neg_of_add_eq_zero_left hlin
            rw [hneg_eq c] at hm_sum
            have hsum_eq : x + x₀ = c / m := (eq_div_iff hm0).mpr (mul_comm m (x + x₀) ▸ hm_sum)
            dsimp only [x₁]
            linear_combination hsum_eq - x₀ * h2_zero
        rw [hT_eq, Set.ncard_pair hx₁_ne_x₀]
      · rw [Set.not_nonempty_iff_eq_empty.mp hT, Set.ncard_empty]
        exact dvd_zero 2
  have hline_ncard : ∀ (m : F) (h1m : ((1 : F), m) ≠ 0) (v : F × F),
      (S ∩ {w : F × F | w - v ∈ (Projectivization.mk F (1, m) h1m).submodule}).ncard =
        ({x : F | x ^ 6 - m * x = v.2 - m * v.1} : Set F).ncard := fun m h1m v ↦ by
    refine Set.ncard_congr (fun w _ ↦ w.1) ?_
      (fun w₁ w₂ ⟨hw₁S, _⟩ ⟨hw₂S, _⟩ h1 ↦ Prod.ext h1 <| by
        change w₁.2 = w₁.1 ^ 6 at hw₁S
        change w₂.2 = w₂.1 ^ 6 at hw₂S
        rw [hw₁S, hw₂S, h1])
      (fun x hx ↦ ⟨(x, x ^ 6), ⟨rfl, ?_⟩, rfl⟩)
    · rintro w ⟨hwS, hwL⟩
      change w.2 = w.1 ^ 6 at hwS
      simp only [Set.mem_ofPred_eq, Projectivization.submodule_mk,
        Submodule.mem_span_singleton] at hwL ⊢
      obtain ⟨t, ht⟩ := hwL
      have ht1 : t = w.1 - v.1 := by simpa using congrArg Prod.fst ht
      have ht2 : t * m = w.2 - v.2 := by simpa using congrArg Prod.snd ht
      rw [ht1, hwS] at ht2
      linear_combination -ht2
    · simp only [Set.mem_ofPred_eq] at hx
      simp only [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton]
      exact ⟨x - v.1, Prod.ext (by simp)
        (by simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_sub]
            linear_combination -hx)⟩
  have hdvd : ∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : F × F,
      ringChar F ^ 1 ∣ (S ∩ {w : F × F | w - v ∈ P.submodule}).ncard := fun P hP v ↦ by
    rw [hrc, pow_one]
    obtain ⟨u₁, hu₁, u₂, hu₂, hne, rfl⟩ := Projectivization.mem_affineDirectionSet_iff.mp hP
    change u₁.2 = u₁.1 ^ 6 at hu₁
    change u₂.2 = u₂.1 ^ 6 at hu₂
    have dx_ne : u₁.1 - u₂.1 ≠ 0 := fun h0 ↦ hne <| Prod.ext h0 <| by
      change u₁.2 - u₂.2 = 0
      rw [hu₁, hu₂, sub_eq_zero.mp h0, sub_self]
    have dy_ne : u₁.2 - u₂.2 ≠ 0 := fun h0 ↦ dx_ne <| sub_eq_zero.mpr <| hf_inj <| by
      dsimp only
      rw [← hu₁, ← hu₂]
      exact sub_eq_zero.mp h0
    let m : F := (u₁.2 - u₂.2) / (u₁.1 - u₂.1)
    have h1m_ne : ((1 : F), m) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
    have hP_eq : Projectivization.mk F (u₁ - u₂) hne = Projectivization.mk F (1, m) h1m_ne :=
      (Projectivization.mk_eq_mk_iff F (u₁ - u₂) (1, m) hne h1m_ne).mpr
        ⟨Units.mk0 (u₁.1 - u₂.1) dx_ne, Prod.ext (by simp [Units.smul_def])
          (by simp [Units.smul_def, m, mul_div_cancel₀ _ dx_ne])⟩
    rw [hP_eq, hline_ncard m h1m_ne v]
    exact hslope_count m (v.2 - m * v.1) (div_ne_zero dy_ne dx_ne)
  have hmax : ∀ e' : ℕ, (∀ P ∈ Projectivization.affineDirectionSet F S, ∀ v : F × F,
      ringChar F ^ e' ∣ (S ∩ {w : F × F | w - v ∈ P.submodule}).ncard) → e' ≤ 1 := fun e' he' ↦ by
    let p00 : F × F := (0, 0)
    let p11 : F × F := (1, 1)
    have h11_ne : p11 - p00 ≠ 0 := fun h ↦ by simpa [p00, p11] using congrArg Prod.fst h
    have h1m1_ne : ((1 : F), (1 : F)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.fst h)
    have hP1 : Projectivization.mk F (1, 1) h1m1_ne ∈ Projectivization.affineDirectionSet F S :=
      ⟨p11, (one_pow 6).symm, p00, (zero_pow (by norm_num : 6 ≠ 0)).symm, h11_ne,
        (Projectivization.mk_eq_mk_iff F (p11 - p00) (1, 1) h11_ne h1m1_ne).mpr
          ⟨1, by simp [p00, p11]⟩⟩
    have hd := he' (Projectivization.mk F (1, 1) h1m1_ne) hP1 p00
    rw [hline_ncard 1 h1m1_ne p00] at hd
    simp only [p00, mul_zero, sub_self] at hd
    rw [hzero_fib 1 one_ne_zero, hrc] at hd
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp (show 2 ^ e' ∣ 2 ^ 1 from hd)
  refine ⟨hdvd, hmax, ?_⟩
  rintro ⟨K, A, hAS⟩
  have hmem_A : ∀ x : F, (x, x ^ 6) ∈ A := fun x ↦
    SetLike.mem_coe.mp (hAS.symm ▸ (rfl : (x, x ^ 6) ∈ S))
  obtain ⟨α, hα0, hα1⟩ : ∃ α : F, α ≠ 0 ∧ α ≠ 1 := by
    let pair01 : Finset F := {0, 1}
    have hp_le : pair01.card ≤ 2 := Finset.card_insert_le 0 {1}
    obtain ⟨α, _, hα⟩ : ∃ α ∈ (Finset.univ : Finset F), α ∉ pair01 := by
      by_contra hall_p
      push Not at hall_p
      rw [Finset.eq_univ_iff_forall.mpr fun z ↦ hall_p z (Finset.mem_univ z), Finset.card_univ,
        hcardF] at hp_le
      omega
    simp only [pair01, Finset.mem_insert, Finset.mem_singleton, not_or] at hα
    exact ⟨α, hα.1, hα.2⟩
  have hcomb_S :=
    hAS ▸ SetLike.mem_coe.mpr (A.smul_vsub_vadd_mem 1 (hmem_A 1) (hmem_A 0) (hmem_A α))
  have heq_pow : α ^ 6 + 1 = (α + 1) ^ 6 := by
    have hpt : ((1 : K) • (((1 : F), (1 : F) ^ 6) -ᵥ ((0 : F), (0 : F) ^ 6)) +ᵥ
        (α, α ^ 6)) = (α + 1, α ^ 6 + 1) := by
      rw [one_smul]
      exact Prod.ext (show (1 : F) - 0 + α = α + 1 by ring)
        (show (1 : F) ^ 6 - (0 : F) ^ 6 + α ^ 6 = α ^ 6 + 1 by ring)
    rwa [hpt] at hcomb_S
  have hα7 : α ^ 7 = 1 := hpow7 α hα0
  have hα1_7 : (α + 1) ^ 7 = 1 := hpow7 (α + 1) fun h0 ↦
    hα1 ((eq_neg_of_add_eq_zero_left h0).trans (hneg_eq 1))
  have hquad_α : α ^ 2 + α + 1 = 0 := by
    linear_combination α * hα1_7 - (α + 1) * hα7 + α * (α + 1) * heq_pow
  have hα3 : α ^ 3 = 1 := by linear_combination (α - 1) * hquad_α
  exact hα1 (by linear_combination -α * (α ^ 3 + 1) * hα3 + hα7)

/-- **Sharpness of exponent maximality `hmax`**: in `GaloisField 3 3 × GaloisField 3 3` (`q = 27`),
`S = {(x, 0)}` has size `27 = q ^ (2 - 1)` and satisfies `hdvd` at `e = 2`, yet `𝔽₂₇` has no
subfield of size `3 ^ 2 = 9`. -/
theorem sharpness_maximality_exponent :
    ({p : GaloisField 3 3 × GaloisField 3 3 | p.2 = 0} : Set _).ncard =
        Nat.card (GaloisField 3 3) ∧
      (∀ P ∈ Projectivization.affineDirectionSet (GaloisField 3 3)
          {p : GaloisField 3 3 × GaloisField 3 3 | p.2 = 0},
        ∀ v : GaloisField 3 3 × GaloisField 3 3, ringChar (GaloisField 3 3) ^ 2 ∣
          ({p : GaloisField 3 3 × GaloisField 3 3 | p.2 = 0} ∩
            {w : GaloisField 3 3 × GaloisField 3 3 | w - v ∈ P.submodule}).ncard) ∧
      ¬ ∃ (K : Subfield (GaloisField 3 3))
          (A : AffineSubspace K (GaloisField 3 3 × GaloisField 3 3)),
          Nat.card K = ringChar (GaloisField 3 3) ^ 2 ∧
            (A : Set (GaloisField 3 3 × GaloisField 3 3)) =
              {p : GaloisField 3 3 × GaloisField 3 3 | p.2 = 0} := by
  set F := GaloisField 3 3
  set S : Set (F × F) := {p : F × F | p.2 = 0}
  have hchar : CharP F 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) F).injective 3
  have hrc : ringChar F = 3 := ringChar.eq F 3
  have hcardF : Nat.card F = 3 ^ 3 := by simpa using GaloisField.card 3 3 (by norm_num)
  have hS_img : S = (fun x : F ↦ (x, (0 : F))) '' Set.univ := by
    ext p
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨_, hx⟩ ↦ by rw [← hx]⟩
  have hS_card : S.ncard = Nat.card F := by
    rw [hS_img, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Set.ncard_univ]
  refine ⟨hS_card, fun P hP v ↦ ?_, ?_⟩
  · rw [hrc]
    obtain ⟨u, hu, w, hw, hne, rfl⟩ := Projectivization.mem_affineDirectionSet_iff.mp hP
    change u.2 = 0 at hu
    change w.2 = 0 at hw
    have huw2 : u.2 - w.2 = 0 := by rw [hu, hw, sub_self]
    have huw1 : u.1 - w.1 ≠ 0 := fun h0 ↦ hne (Prod.ext h0 huw2)
    by_cases hv2 : v.2 = 0
    · have hfull : S ∩ {z : F × F | z - v ∈ (Projectivization.mk F (u - w) hne).submodule} = S := by
        ext z
        simp only [Set.mem_inter_iff, S, Set.mem_ofPred_eq, Projectivization.submodule_mk,
          Submodule.mem_span_singleton, and_iff_left_iff_imp]
        refine fun hz2 ↦ ⟨(z.1 - v.1) / (u.1 - w.1), Prod.ext ?_ ?_⟩
        · exact div_mul_cancel₀ (z.1 - v.1) huw1
        · change (z.1 - v.1) / (u.1 - w.1) * (u.2 - w.2) = z.2 - v.2
          rw [huw2, mul_zero, hz2, hv2, sub_self]
      rw [hfull, hS_card, hcardF]
      norm_num
    · have hemp : S ∩ {z : F × F | z - v ∈ (Projectivization.mk F (u - w) hne).submodule} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz2, hzm⟩ ↦ by
          rw [Set.mem_ofPred_eq, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hzm
          obtain ⟨c, hc⟩ := hzm
          have hs : c * (u.2 - w.2) = z.2 - v.2 := congrArg Prod.snd hc
          rw [huw2, mul_zero, hz2] at hs
          exact hv2 (sub_eq_zero.mp hs.symm).symm
      rw [hemp, Set.ncard_empty]
      exact dvd_zero _
  · rintro ⟨K, _, hKcard, _⟩
    rw [hrc] at hKcard
    have hpow : (3 ^ 2) ^ Module.finrank K F = 3 ^ 3 := by
      rw [← hKcard, ← Module.natCard_eq_pow_finrank (K := K) (V := F), hcardF]
    rw [← pow_mul] at hpow
    have hmul : 2 * Module.finrank K F = 3 := Nat.pow_right_injective (by norm_num) hpow
    omega

/-- **Sharpness of prime-power multiplicity `hdvd`**: on `ZMod 3 × ZMod 3`, `{(x, x ^ 2)}` has size
`3 = q ^ (2 - 1)` and omits `(0, 1)`, yet is not an affine subspace over any subfield. -/
theorem sharpness_primePow_divisibility :
    ({p : ZMod 3 × ZMod 3 | p.2 = p.1 ^ 2} : Set _).ncard = Nat.card (ZMod 3) ∧
      (∃ P₀ : ℙ (ZMod 3) (ZMod 3 × ZMod 3),
        P₀ ∉ Projectivization.affineDirectionSet (ZMod 3) {p : ZMod 3 × ZMod 3 | p.2 = p.1 ^ 2}) ∧
      ¬ ∃ (K : Subfield (ZMod 3)) (A : AffineSubspace K (ZMod 3 × ZMod 3)),
        (A : Set (ZMod 3 × ZMod 3)) = {p : ZMod 3 × ZMod 3 | p.2 = p.1 ^ 2} := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set S : Set (ZMod 3 × ZMod 3) := {p | p.2 = p.1 ^ 2}
  have hS_img : S = (fun x : ZMod 3 ↦ (x, x ^ 2)) '' Set.univ := by
    ext p
    simp only [S, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨_, hx⟩ ↦ by rw [← hx]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hS_img, Set.ncard_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h), Set.ncard_univ]
  · have hv01 : ((0 : ZMod 3), (1 : ZMod 3)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
    refine ⟨Projectivization.mk (ZMod 3) (0, 1) hv01, ?_⟩
    rintro ⟨u, hu, w, hw, hne, hmk⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (ZMod 3) (u - w) (0, 1) hne hv01).mp hmk
    have hx_eq : u.1 = w.1 :=
      sub_eq_zero.mp (by simpa [Units.smul_def] using (congrArg Prod.fst hc).symm)
    change u.2 = u.1 ^ 2 at hu
    change w.2 = w.1 ^ 2 at hw
    exact hne (Prod.ext (sub_eq_zero.mpr hx_eq) (by simp [hu, hw, hx_eq]))
  · rintro ⟨K, A, hAS⟩
    let p0 : ZMod 3 × ZMod 3 := (0, 0)
    let p1 : ZMod 3 × ZMod 3 := (1, 1)
    let p2 : ZMod 3 × ZMod 3 := (2, 2)
    have h0_mem : p0 ∈ A := SetLike.mem_coe.mp (hAS.symm ▸ (zero_pow (by norm_num : 2 ≠ 0)).symm)
    have h1_mem : p1 ∈ A := SetLike.mem_coe.mp (hAS.symm ▸ (one_pow 2).symm)
    have hcomb := hAS ▸ SetLike.mem_coe.mpr (A.smul_vsub_vadd_mem (1 : K) h1_mem h0_mem h1_mem)
    have hpt : (1 : K) • (p1 -ᵥ p0) +ᵥ p1 = p2 := by
      rw [one_smul]
      exact Prod.ext (show (1 : ZMod 3) - 0 + 1 = 2 by ring)
        (show (1 : ZMod 3) - 0 + 1 = 2 by ring)
    rw [hpt] at hcomb
    change (2 : ZMod 3) = (2 : ZMod 3) ^ 2 at hcomb
    have hdvd3 := (CharP.cast_eq_zero_iff (ZMod 3) 3 2).mp
      (show ((2 : ℕ) : ZMod 3) = 0 by
        change (2 : ZMod 3) = 0
        linear_combination -hcomb)
    omega

end LinearAlgebra.LinearSet.SubfieldSetSlice
