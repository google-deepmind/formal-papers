module

public import PaperLib.Combinatorics.Matroid.Flat
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import PaperLib.Order.Monotone.UnimodalSequence
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
public import Mathlib.Order.Grade

import PaperLib.Combinatorics.Enumerative.CrossCut
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Flat-Lattice Möbius Functions, Whitney Numbers, and Reduced Characteristic Polynomials

Geometric flat-lattice Möbius expansions, Whitney numbers, Rota's strict sign-alternation theorem,
reduced characteristic polynomials, Crapo's beta, and rank-`≤ 3` log-concavity for finite matroids.

## Main declarations
- `Matroid.Flat.instFinite`, `Matroid.Flat.instLocallyFiniteOrder`,
  `Matroid.Flat.instGradeOrderNat`, `Matroid.Flat.isoOrderIso`, `Matroid.flatMobius`,
  `Matroid.whitneySecond`, `Matroid.whitneyFirst`, `Matroid.unsignedWhitneyFirst`,
  `Matroid.reducedCharPoly`, `Matroid.reducedCharCoeff`, `Matroid.flatMobius_bot_eq_finsum_closure`,
  `Matroid.charPoly_eq_sum_whitneyFirst`, `Matroid.unsignedWhitneyFirst_eq_ncard_isNBC`,
  `Matroid.exists_isBase_isNBC`, `Matroid.Flat.intervalOrderIsoMinorFlat`,
  `Matroid.rota_flatMobius_sign_pos`, `Matroid.charPoly_eq_X_sub_one_mul_reducedCharPoly`,
  `Matroid.reducedCharCoeff_eq_sum_unsignedWhitneyFirst`,
  `Matroid.reducedCharCoeff_eq_neg_one_pow_mul_sum_whitneyFirst`,
  `Matroid.neg_one_pow_mul_eval_one_reducedCharPoly_eq_crapoBeta`,
  `Matroid.unsignedWhitneyFirst_logConcave_of_reducedCharCoeff`,
  `Matroid.two_mul_reducedCharCoeff_two_le_of_rank_eq_three`,
  `Matroid.unsignedWhitneyFirst_logConcave_of_rank_le_three`.

## References

* Darij Grinberg, *Generalized Whitney formulas for broken circuits in ambigraphs and matroids*,
  arXiv:1604.03063 (2016) (source licensed under CC0 1.0).
-/

@[expose] public section
open Set Polynomial
namespace Matroid
/-! ### 1. Finite and Graded Lattice Instances on `M.Flat` -/
namespace Flat
variable {α β : Type*} {M : Matroid α} {N : Matroid β}
/-- On a finite matroid `M`, the bundled flat lattice `M.Flat` is finite. -/
instance instFinite (M : Matroid α) [M.Finite] : _root_.Finite M.Flat :=
  have : _root_.Finite ↥(𝒫 M.E) := M.ground_finite.powerset.to_subtype
  .of_injective (fun F : M.Flat ↦ (⟨F, F.subset_ground⟩ : 𝒫 M.E))
    fun _ _ h ↦ SetLike.coe_injective (congrArg Subtype.val h)

/-- On a finite matroid `M`, `M.Flat` is a locally finite order. -/
noncomputable instance instLocallyFiniteOrder (M : Matroid α) [M.Finite] :
    LocallyFiniteOrder M.Flat := .ofFiniteIcc fun _ _ ↦ Set.toFinite _

private lemma rk_insert_flat_eq [RankFinite M] {F : M.Flat} {e : α} (heE : e ∈ M.E)
    (heF : e ∉ (F : Set α)) : M.rk (insert e (F : Set α)) = M.rk (F : Set α) + 1 := by
  have h1 := M.eRk_insert_eq_add_one (X := (F : Set α)) ⟨heE, by rwa [F.closure_coe]⟩
  rwa [← cast_rk_eq (M.isRkFinite_set _), ← cast_rk_eq (M.isRkFinite_set _), ← Nat.cast_one,
    ← Nat.cast_add, Nat.cast_inj] at h1

/-- On a finite-rank matroid `M`, `M.Flat` is an `ℕ`-graded order graded by subset rank `M.rk`. -/
noncomputable instance instGradeOrderNat (M : Matroid α) [RankFinite M] : GradeOrder ℕ M.Flat where
  grade F := M.rk (F : Set α)
  grade_strictMono F₁ F₂ hlt := by
    obtain ⟨e, he₂, he₁⟩ := exists_of_ssubset hlt
    have := rk_insert_flat_eq (F₂.subset_ground he₂) he₁
    have := M.rk_mono (insert_subset he₂ hlt.le)
    change M.rk (F₁ : Set α) < M.rk (F₂ : Set α); omega
  covBy_grade _ F₂ hcov := by
    obtain ⟨e, ⟨he₂, he₁⟩, hcl⟩ := covBy_iff_exists.mp hcov
    exact Nat.covBy_iff_add_one_eq.mpr
      (by rw [← hcl, rk_closure_eq, rk_insert_flat_eq (F₂.subset_ground he₂) he₁])

/-- The `ℕ`-grade of a bundled flat `F : M.Flat` equals its subset rank `M.rk F`. -/
@[simp, grind =] theorem grade_nat_eq_rk [RankFinite M] (F : M.Flat) :
    grade ℕ F = M.rk (F : Set α) := rfl

/-- Order isomorphism between flat lattices induced by a bundled matroid isomorphism `M.Iso N`. -/
def isoOrderIso (e : M.Iso N) : M.Flat ≃o N.Flat where
  toFun F := ⟨e.image F, (e.isFlat_image_iff F.subset_ground).mpr F.isFlat⟩
  invFun G := ⟨e.symm.image G, (e.symm.isFlat_image_iff G.subset_ground).mpr G.isFlat⟩
  left_inv F := SetLike.coe_injective (e.symm_image_image F.subset_ground)
  right_inv G := SetLike.coe_injective (e.image_symm_image G.subset_ground)
  map_rel_iff' {F₁ F₂} := ⟨fun h ↦ by
    simpa [e.symm_image_image F₁.subset_ground, e.symm_image_image F₂.subset_ground] using
      e.symm.image_mono h, fun h ↦ e.image_mono h⟩

/-- Definitional unfolding of `Matroid.Flat.isoOrderIso`. -/
lemma isoOrderIso_def (e : M.Iso N) (F : M.Flat) :
    isoOrderIso e F = ⟨e.image F, (e.isFlat_image_iff F.subset_ground).mpr F.isFlat⟩ := rfl

/-- Underlying set of the image of a flat under `Matroid.Flat.isoOrderIso`. -/
@[simp, norm_cast, grind =] lemma coe_isoOrderIso_apply (e : M.Iso N) (F : M.Flat) :
    ((isoOrderIso e F : N.Flat) : Set β) = e.image F := rfl

/-- Underlying set of the inverse image of a flat under `Matroid.Flat.isoOrderIso`. -/
@[simp, norm_cast, grind =] lemma coe_isoOrderIso_symm_apply (e : M.Iso N) (G : N.Flat) :
    (((isoOrderIso e).symm G : M.Flat) : Set α) = e.symm.image G := rfl

/-- Rank preservation under `Matroid.Flat.isoOrderIso`. -/
lemma rk_isoOrderIso_apply (e : M.Iso N) (F : M.Flat) :
    N.rk (isoOrderIso e F : Set β) = M.rk (F : Set α) := e.rk_image F.subset_ground

/-- Restriction of a finite matroid to a bundled flat is finite. -/
instance instFiniteRestrict (M : Matroid α) [M.Finite] (F : M.Flat) : (M ↾ (F : Set α)).Finite :=
  restrict_finite (M.set_finite F F.subset_ground)
end Flat
/-! ### 2. Flat-Lattice Möbius Function, Whitney Numbers, and Reduced Characteristic Polynomial -/
section WhitneyDefs
variable {α β : Type*} {M : Matroid α} {N : Matroid β}
/-- The integer-valued order-theoretic Möbius function $\mu_{\mathcal{L}(M)}(G, F)$ on `M.Flat`. -/
noncomputable def flatMobius (M : Matroid α) [M.Finite] (G F : M.Flat) : ℤ :=
  let _ : DecidableEq M.Flat := Classical.decEq M.Flat; IncidenceAlgebra.mu ℤ G F

/-- Definitional unfolding of `Matroid.flatMobius`. -/
lemma flatMobius_def (M : Matroid α) [M.Finite] (G F : M.Flat) : M.flatMobius G F =
    (let _ : DecidableEq M.Flat := Classical.decEq M.Flat; IncidenceAlgebra.mu ℤ G F) := rfl

private lemma flatMobius_eq_mu (M : Matroid α) [M.Finite] [DecidableEq M.Flat] (G F : M.Flat) :
    M.flatMobius G F = IncidenceAlgebra.mu ℤ G F := by
  have hd : Classical.decEq M.Flat = ‹DecidableEq M.Flat› := Subsingleton.elim _ _
  change @IncidenceAlgebra.mu ℤ M.Flat _ _ _ _ (Classical.decEq M.Flat) G F = _; rw [hd]

/-- Diagonal value of the flat-lattice Möbius function: $\mu(F, F) = 1$. -/
@[simp, grind =] theorem flatMobius_self (M : Matroid α) [M.Finite] (F : M.Flat) :
    M.flatMobius F F = 1 := by classical simp [flatMobius_eq_mu]

/-- Left `Finset.Icc` Möbius orthogonality on `M.Flat`. -/
theorem sum_Icc_flatMobius_left (M : Matroid α) [M.Finite] [DecidableEq M.Flat] (G F : M.Flat) :
    ∑ H ∈ Finset.Icc G F, M.flatMobius H F = if G = F then 1 else 0 := by
  simp_rw [flatMobius_eq_mu]; exact IncidenceAlgebra.sum_Icc_mu_left G F

/-- Right `Finset.Icc` Möbius orthogonality on `M.Flat`. -/
theorem sum_Icc_flatMobius_right (M : Matroid α) [M.Finite] [DecidableEq M.Flat] (G F : M.Flat) :
    ∑ H ∈ Finset.Icc G F, M.flatMobius G H = if G = F then 1 else 0 := by
  simp_rw [flatMobius_eq_mu]; exact IncidenceAlgebra.sum_Icc_mu_right G F

/-- Invariance of the flat-lattice Möbius function under matroid isomorphism. -/
@[simp] theorem Iso.flatMobius_map [M.Finite] [N.Finite] (e : M.Iso N) (G F : M.Flat) :
    N.flatMobius (Flat.isoOrderIso e G) (Flat.isoOrderIso e F) = M.flatMobius G F := by
  classical simp_rw [flatMobius_eq_mu]; exact (Flat.isoOrderIso e).mu_map G F

/-- The `k`-th Whitney number of the second kind $W_k(M)$, counting rank-`k` flats of `M`. -/
noncomputable def whitneySecond (M : Matroid α) (k : ℕ) : ℕ :=
  {F : M.Flat | M.rk (F : Set α) = k}.ncard

/-- Definitional unfolding of `Matroid.whitneySecond`. -/
lemma whitneySecond_def (M : Matroid α) (k : ℕ) :
    M.whitneySecond k = {F : M.Flat | M.rk (F : Set α) = k}.ncard := rfl

private lemma rk_bot_flat (M : Matroid α) : M.rk ((⊥ : M.Flat) : Set α) = 0 := by
  rw [Flat.coe_bot, loops, rk_closure_eq, rk_empty]

private lemma rk_flat_eq_zero_iff [RankFinite M] {F : M.Flat} : M.rk (F : Set α) = 0 ↔ F = ⊥ :=
  ⟨fun h0 ↦ by_contra fun hne ↦ by
    simpa [rk_bot_flat, h0] using grade_strictMono (𝕆 := ℕ) (bot_lt_iff_ne_bot.mpr hne),
    (· ▸ rk_bot_flat M)⟩

private lemma rk_flat_eq_rank_iff [RankFinite M] {F : M.Flat} : M.rk (F : Set α) = M.rank ↔ F = ⊤ :=
  ⟨fun hr ↦ by_contra fun hne ↦ by
    simpa [Flat.coe_top, rk_ground, hr] using grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.mpr hne),
    (· ▸ by rw [Flat.coe_top, rk_ground])⟩

private lemma rk_flat_set_eq_empty_of_gt [RankFinite M] {k : ℕ} (hk : M.rank < k) :
    {F : M.Flat | M.rk (F : Set α) = k} = ∅ :=
  Set.ext fun F ↦ by simp [((M.rk_le_rank (F : Set α)).trans_lt hk).ne]

/-- Every finite-rank matroid has a unique rank-$0$ flat, so $W_0(M) = 1$. -/
@[simp] theorem whitneySecond_zero (M : Matroid α) [RankFinite M] : M.whitneySecond 0 = 1 := by
  simp only [whitneySecond_def, rk_flat_eq_zero_iff, ofPred_eq_eq_singleton, ncard_singleton]

/-- Every finite-rank matroid has a unique full-rank flat, so $W_{r(M)}(M) = 1$. -/
@[simp] theorem whitneySecond_rank (M : Matroid α) [RankFinite M] : M.whitneySecond M.rank = 1 := by
  simp only [whitneySecond_def, rk_flat_eq_rank_iff, ofPred_eq_eq_singleton, ncard_singleton]

/-- In a finite-rank matroid `M`, `M.whitneySecond k = 0` whenever `M.rank < k`. -/
theorem whitneySecond_eq_zero_of_gt_rank [RankFinite M] {k : ℕ} (hk : M.rank < k) :
    M.whitneySecond k = 0 := by rw [whitneySecond_def, rk_flat_set_eq_empty_of_gt hk, ncard_empty]

private lemma isoOrderIso_bijOn_rk (e : M.Iso N) (k : ℕ) : BijOn (Flat.isoOrderIso e)
    {F : M.Flat | M.rk (F : Set α) = k} {G : N.Flat | N.rk (G : Set β) = k} :=
  ⟨fun F hF ↦ by change N.rk (Flat.isoOrderIso e F : Set β) = k; rwa [Flat.rk_isoOrderIso_apply],
    (Flat.isoOrderIso e).injective.injOn, fun G hG ↦ ⟨(Flat.isoOrderIso e).symm G,
      by simpa [e.symm.rk_image G.subset_ground] using hG, (Flat.isoOrderIso e).apply_symm_apply G⟩⟩

/-- Isomorphic matroids have identical Whitney numbers of the second kind. -/
theorem Iso.whitneySecond_eq (e : M.Iso N) (k : ℕ) : M.whitneySecond k = N.whitneySecond k :=
  (isoOrderIso_bijOn_rk e k).ncard_eq

/-- The `k`-th signed Whitney number of the first kind $w_k(M) = \sum_{r(F) = k} \mu(\bot, F)$. -/
noncomputable def whitneyFirst (M : Matroid α) [M.Finite] (k : ℕ) : ℤ :=
  ∑ᶠ F ∈ {F : M.Flat | M.rk (F : Set α) = k}, M.flatMobius ⊥ F

/-- Definitional unfolding of `Matroid.whitneyFirst`. -/
lemma whitneyFirst_def (M : Matroid α) [M.Finite] (k : ℕ) :
    M.whitneyFirst k = ∑ᶠ F ∈ {F : M.Flat | M.rk (F : Set α) = k}, M.flatMobius ⊥ F := rfl

/-- The `k`-th unsigned Whitney number of the first kind $w_k^+(M) = (-1)^k w_k(M)$. -/
noncomputable def unsignedWhitneyFirst (M : Matroid α) [M.Finite] (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * M.whitneyFirst k

/-- Definitional unfolding of `Matroid.unsignedWhitneyFirst`. -/
lemma unsignedWhitneyFirst_def (M : Matroid α) [M.Finite] (k : ℕ) :
    M.unsignedWhitneyFirst k = (-1 : ℤ) ^ k * M.whitneyFirst k := rfl

/-- The $0$-th signed Whitney number of the first kind equals $1$. -/
@[simp] theorem whitneyFirst_zero (M : Matroid α) [M.Finite] : M.whitneyFirst 0 = 1 := by
  simp only [whitneyFirst_def, rk_flat_eq_zero_iff, ofPred_eq_eq_singleton, finsum_mem_singleton,
    flatMobius_self]

/-- The $0$-th unsigned Whitney number of the first kind equals $1$. -/
@[simp] theorem unsignedWhitneyFirst_zero (M : Matroid α) [M.Finite] :
    M.unsignedWhitneyFirst 0 = 1 := by simp [unsignedWhitneyFirst_def]

private lemma whitneyFirst_rank (M : Matroid α) [M.Finite] :
    M.whitneyFirst M.rank = M.flatMobius ⊥ ⊤ := by
  simp only [whitneyFirst_def, rk_flat_eq_rank_iff, ofPred_eq_eq_singleton, finsum_mem_singleton]

/-- For a finite matroid `M`, `M.whitneyFirst k = 0` whenever `M.rank < k`. -/
theorem whitneyFirst_eq_zero_of_gt_rank [M.Finite] {k : ℕ} (hk : M.rank < k) :
    M.whitneyFirst k = 0 := by
  rw [whitneyFirst_def, rk_flat_set_eq_empty_of_gt hk, finsum_mem_empty]

/-- Isomorphic finite matroids have identical signed Whitney numbers of the first kind. -/
theorem Iso.whitneyFirst_eq [M.Finite] [N.Finite] (e : M.Iso N) (k : ℕ) :
    M.whitneyFirst k = N.whitneyFirst k :=
  finsum_mem_eq_of_bijOn (Flat.isoOrderIso e) (isoOrderIso_bijOn_rk e k) fun F _ ↦ by
    rw [← e.flatMobius_map ⊥ F, (Flat.isoOrderIso e).map_bot]

/-- Isomorphic finite matroids have identical unsigned Whitney numbers of the first kind. -/
theorem Iso.unsignedWhitneyFirst_eq [M.Finite] [N.Finite] (e : M.Iso N) (k : ℕ) :
    M.unsignedWhitneyFirst k = N.unsignedWhitneyFirst k := congrArg _ (e.whitneyFirst_eq k)

/-- Reduced characteristic polynomial $\overline{\chi}_M(t) := \chi_M(t) /_{\mathrm{m}} (t - 1)$. -/
noncomputable def reducedCharPoly (M : Matroid α) : Polynomial ℤ := M.charPoly /ₘ (X - 1)

/-- Definitional unfolding of `Matroid.reducedCharPoly`. -/
lemma reducedCharPoly_def (M : Matroid α) : M.reducedCharPoly = M.charPoly /ₘ (X - 1) := rfl

/-- Isomorphic matroids have identical reduced characteristic polynomials. -/
theorem Iso.reducedCharPoly_eq (e : M.Iso N) : M.reducedCharPoly = N.reducedCharPoly :=
  congrArg (· /ₘ (X - 1)) e.charPoly_eq

/-- Unsigned reduced coefficient $\mu^k(M) := (-1)^k [t^{r(M) - 1 - k}] \overline{\chi}_M(t)$. -/
noncomputable def reducedCharCoeff (M : Matroid α) (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * M.reducedCharPoly.coeff (M.rank - 1 - k)

/-- Definitional unfolding of `Matroid.reducedCharCoeff`. -/
lemma reducedCharCoeff_def (M : Matroid α) (k : ℕ) :
    M.reducedCharCoeff k = (-1 : ℤ) ^ k * M.reducedCharPoly.coeff (M.rank - 1 - k) := rfl

/-- Formula for `M.reducedCharCoeff k` when `M.rank = d + 1`. -/
theorem reducedCharCoeff_of_rank_eq_succ {d : ℕ} (hd : M.rank = d + 1) (k : ℕ) :
    M.reducedCharCoeff k = (-1 : ℤ) ^ k * M.reducedCharPoly.coeff (d - k) := by
  simp [reducedCharCoeff_def, hd]

/-- Isomorphic matroids have identical unsigned reduced characteristic coefficients. -/
theorem Iso.reducedCharCoeff_eq (e : M.Iso N) (k : ℕ) :
    M.reducedCharCoeff k = N.reducedCharCoeff k := by
  simp [reducedCharCoeff_def, e.reducedCharPoly_eq, e.rank_eq]
end WhitneyDefs
/-! ### 3. Flat-Lattice Möbius Expansion and Rota's Strict Sign-Alternation Theorem -/
section MobiusAndRota
variable {α : Type*} {M : Matroid α}
private lemma bot_flat_coe_eq_empty (M : Matroid α) [M.Loopless] :
    ((⊥ : M.Flat) : Set α) = ∅ := by rw [Flat.coe_bot, M.loopless_iff.mp ‹M.Loopless›]

private lemma closure_fiber_sum {β : Type*} [AddCommMonoid β] [M.Finite] [DecidableEq M.Flat]
    {H K : M.Flat} (hKH : K ≤ H) (hfinP : (𝒫 (H : Set α)).Finite) (w : Set α → β) :
    ∑ A ∈ hfinP.toFinset.filter (fun A ↦ Flat.ofClosure M A = K), w A =
      ∑ᶠ A ∈ {A : Set α | A ⊆ (K : Set α) ∧ M.closure A = K}, w A := by
  have hfinK : {A : Set α | A ⊆ (K : Set α) ∧ M.closure A = K}.Finite :=
    (M.set_finite K K.subset_ground).powerset.subset fun _ hA ↦ hA.1
  rw [finsum_mem_eq_finite_toFinset_sum _ hfinK]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext A; simp only [Finset.mem_filter, Finite.mem_toFinset, mem_powerset_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hAH, hcl⟩ ↦ ⟨congrArg SetLike.coe hcl ▸ M.subset_closure A
    (hAH.trans H.subset_ground), congrArg SetLike.coe hcl⟩,
    fun ⟨hAK, hcl⟩ ↦ ⟨hAK.trans hKH, SetLike.coe_injective hcl⟩⟩

/-- **Loopless Flat-Lattice Möbius Formula**: `M.flatMobius ⊥ F = ∑_{A ⊆ F, cl(A) = F} (-1)^|A|`. -/
theorem flatMobius_bot_eq_finsum_closure (M : Matroid α) [M.Finite] [M.Loopless] (F : M.Flat) :
    M.flatMobius ⊥ F = ∑ᶠ A ∈ {A : Set α | A ⊆ F ∧ M.closure A = F}, (-1 : ℤ) ^ A.ncard := by
  classical
  rw [flatMobius_eq_mu]
  let f : M.Flat → ℤ := fun H ↦ ∑ᶠ A ∈ {A : Set α | A ⊆ H ∧ M.closure A = H}, (-1 : ℤ) ^ A.ncard
  let g : M.Flat → ℤ := fun H ↦ if H = ⊥ then 1 else 0
  have hfg (H : M.Flat) : g H = ∑ K ∈ Finset.Iic H, f K := by
    have hfinP : (𝒫 (H : Set α)).Finite := (M.set_finite H H.subset_ground).powerset
    have hmaps : ∀ A ∈ hfinP.toFinset, Flat.ofClosure M A ∈ Finset.Iic H := fun A hA ↦
      Finset.mem_Iic.mpr (Flat.ofClosure_le_iff.mpr
        (inter_subset_left.trans (hfinP.mem_toFinset.mp hA)))
    have hsum : ∑ K ∈ Finset.Iic H, f K = ∑ A ∈ hfinP.toFinset, (-1 : ℤ) ^ (A : Set α).ncard := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      exact Finset.sum_congr rfl fun K hK ↦ (closure_fiber_sum (Finset.mem_Iic.mp hK) hfinP _).symm
    rw [hsum, ← finsum_mem_eq_finite_toFinset_sum _ hfinP]
    by_cases hH : H = ⊥
    · subst hH; simp [g, bot_flat_coe_eq_empty M]
    · obtain ⟨x, hx⟩ : (H : Set α).Nonempty := ne_empty_iff_nonempty.mp fun hemp ↦
        hH (SetLike.coe_injective (hemp.trans (bot_flat_coe_eq_empty M).symm))
      have h1 : ∀ A ∈ 𝒫 ((H : Set α) \ {x}),
          (-1 : ℤ) ^ (insert x A).ncard = (-1 : ℤ) * (-1 : ℤ) ^ A.ncard := fun A hA ↦ by
        rw [ncard_insert_of_notMem (fun h ↦ (hA h).2 rfl)
          ((M.set_finite H H.subset_ground).sdiff.subset hA), pow_succ']
      rw [finsum_mem_powerset_sdiff_elem (M.set_finite H H.subset_ground) hx,
        finsum_mem_congr rfl h1, ← mul_finsum_mem, neg_one_mul, add_neg_cancel]
      exact ite_eq_right hH
  rw [← show ∑ H ∈ Finset.Iic F, IncidenceAlgebra.mu ℤ H F * g H = IncidenceAlgebra.mu ℤ ⊥ F by
      simp [g, mul_ite], ← IncidenceAlgebra.moebius_inversion_bot f g hfg F]

/-- **Flat-Lattice Expansion**: for loopless finite `M`, `χ_M(t) = ∑_F μ(⊥, F) t^{r(M) - r(F)}`. -/
theorem charPoly_eq_finsum_flat (M : Matroid α) [M.Finite] [M.Loopless] : M.charPoly =
    ∑ᶠ F : M.Flat, C (M.flatMobius ⊥ F) * X ^ (M.rank - M.rk (F : Set α)) := by
  classical
  have hfinF : (univ : Set M.Flat).Finite := Set.toFinite _
  have hfinP : (𝒫 ((⊤ : M.Flat) : Set α)).Finite := Flat.coe_top.symm ▸ M.ground_finite.powerset
  have hcp : M.charPoly =
      ∑ᶠ A ∈ 𝒫 ((⊤ : M.Flat) : Set α), (-1 : Polynomial ℤ) ^ A.ncard * X ^ M.corank A := by
    rw [Flat.coe_top, M.charPoly_def]; exact finsum_subtype_eq_finsum_cond
      (f := fun A ↦ (-1 : Polynomial ℤ) ^ A.ncard * X ^ M.corank A) (· ⊆ M.E)
  rw [hcp, finsum_mem_eq_finite_toFinset_sum _ hfinP, ← finsum_mem_univ,
    finsum_mem_eq_finite_toFinset_sum _ hfinF,
    ← Finset.sum_fiberwise_of_maps_to (fun A (_ : A ∈ hfinP.toFinset) ↦
      show Flat.ofClosure M A ∈ hfinF.toFinset by simp)]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  have hfinA : {A : Set α | A ⊆ (F : Set α) ∧ M.closure A = F}.Finite :=
    (M.set_finite F F.subset_ground).powerset.subset fun _ hA ↦ hA.1
  rw [closure_fiber_sum (le_top : F ≤ ⊤) hfinP, flatMobius_bot_eq_finsum_closure M F,
    finsum_mem_eq_finite_toFinset_sum _ hfinA, finsum_mem_eq_finite_toFinset_sum _ hfinA, map_sum,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun A hA ↦ by
    rw [corank_def, ← rk_closure_eq, (hfinA.mem_toFinset.mp hA).2, map_pow, map_neg, map_one]

/-- **Whitney-Number Expansion**: for loopless finite `M`, `χ_M(t) = ∑_k w_k(M) t^{r(M) - k}`. -/
theorem charPoly_eq_sum_whitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] : M.charPoly =
    ∑ k ∈ Finset.range (M.rank + 1), C (M.whitneyFirst k) * X ^ (M.rank - k) := by
  classical
  have hfinF : (univ : Set M.Flat).Finite := Set.toFinite _
  rw [charPoly_eq_finsum_flat M, ← finsum_mem_univ, finsum_mem_eq_finite_toFinset_sum _ hfinF,
    ← Finset.sum_fiberwise_of_maps_to (fun F (_ : F ∈ hfinF.toFinset) ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (M.rk_le_rank (F : Set α))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfinK : {F : M.Flat | M.rk (F : Set α) = k}.Finite := Set.toFinite _
  rw [whitneyFirst_def, finsum_mem_eq_finite_toFinset_sum _ hfinK, map_sum, Finset.sum_mul]
  exact Finset.sum_congr (by ext F; simp) fun F hF ↦ by rw [hfinK.mem_toFinset.mp hF]

/-- For a loopless finite matroid `M` and `k ≤ M.rank`, `[t^{r(M) - k}] χ_M(t) = w_k(M)`. -/
theorem coeff_charPoly_sub_eq_whitneyFirst (M : Matroid α) [M.Finite] [M.Loopless] {k : ℕ}
    (hk : k ≤ M.rank) : M.charPoly.coeff (M.rank - k) = M.whitneyFirst k := by
  rw [charPoly_eq_sum_whitneyFirst M, finsetSum_coeff, Finset.sum_eq_single k]; · simp
  · intro j hj _; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [coeff_X_pow, show M.rank - k ≠ M.rank - j by omega]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

/-- For linearly ordered loopless finite `M` and `k ≤ M.rank`, `w_k^+(M)` counts `k`-NBC sets. -/
theorem unsignedWhitneyFirst_eq_ncard_isNBC [LinearOrder α] (M : Matroid α)
    [M.Finite] [M.Loopless] {k : ℕ} (hk : k ≤ M.rank) :
    M.unsignedWhitneyFirst k = ({I : Set α | M.IsNBC I ∧ I.ncard = k}.ncard : ℤ) := by
  classical
  have hfinNBC : {I : Set α | M.IsNBC I}.Finite :=
    M.ground_finite.powerset.subset fun _ hI ↦ hI.subset_ground
  have hfinK : {I : Set α | M.IsNBC I ∧ I.ncard = k}.Finite := hfinNBC.subset fun _ h ↦ h.1
  have hnbc : M.charPoly =
      ∑ᶠ I ∈ {I : Set α | M.IsNBC I}, (-1 : Polynomial ℤ) ^ I.ncard * X ^ (M.rank - I.ncard) :=
    M.charPoly_eq_finsum_isNBC.trans <| finsum_subtype_eq_finsum_cond
      (f := fun I ↦ (-1 : Polynomial ℤ) ^ I.ncard * X ^ (M.rank - I.ncard)) M.IsNBC
  rw [unsignedWhitneyFirst_def, ← coeff_charPoly_sub_eq_whitneyFirst M hk, hnbc,
    finsum_mem_eq_finite_toFinset_sum _ hfinNBC, finsetSum_coeff, Finset.mul_sum,
    ← Finset.sum_subset (fun _ hI ↦ hfinNBC.mem_toFinset.mpr (hfinK.mem_toFinset.mp hI).1)]
  · rw [Finset.sum_congr rfl (g := fun _ ↦ (1 : ℤ)) (fun I hI ↦ by
        rw [(hfinK.mem_toFinset.mp hI).2, show (-1 : Polynomial ℤ) ^ k = C ((-1 : ℤ) ^ k) by simp,
          coeff_C_mul, coeff_X_pow_self, mul_one, ← pow_add, show k + k = 2 * k by omega, pow_mul]
        norm_num), Finset.sum_const, nsmul_eq_mul, mul_one, ncard_eq_toFinset_card _ hfinK]
  · intro I hI hInot; have hNBC : M.IsNBC I := hfinNBC.mem_toFinset.mp hI
    have := hNBC.indep.rk_eq_ncard ▸ M.rk_le_rank I
    have : I.ncard ≠ k := fun hc ↦ hInot (hfinK.mem_toFinset.mpr ⟨hNBC, hc⟩)
    rw [show (-1 : Polynomial ℤ) ^ I.ncard = C ((-1 : ℤ) ^ I.ncard) by simp, coeff_C_mul,
      coeff_X_pow, ite_eq_right (show M.rank - k ≠ M.rank - I.ncard by omega), mul_zero, mul_zero]

/-- Every linearly ordered loopless finite matroid `M` admits a no-broken-circuit (`IsNBC`) base. -/
theorem exists_isBase_isNBC [LinearOrder α] (M : Matroid α) [M.Finite] [M.Loopless] :
    ∃ B : Set α, M.IsBase B ∧ M.IsNBC B := by
  classical
  let E₀ := M.ground_finite.toFinset; let idx : α → ℕ := fun x ↦ (E₀.filter (· < x)).card
  let F : Set α → Finset α := fun S ↦ E₀.filter (· ∈ S)
  let wt : Set α → ℕ := fun S ↦ ∑ x ∈ F S, idx x
  have hfinB : {B : Set α | M.IsBase B}.Finite :=
    M.ground_finite.powerset.subset fun _ hB ↦ hB.subset_ground
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image hfinB.toFinset wt
    (hfinB.toFinset_nonempty.mpr M.exists_isBase); have hB := hfinB.mem_toFinset.mp hBmem
  refine ⟨B, hB, hB.subset_ground, ?_⟩; rintro _ ⟨C, e0, hC, heMin, rfl⟩ hCB
  obtain ⟨z, hzC, hze⟩ := (M.loopless_iff_forall_isCircuit.mp ‹M.Loopless› C hC).exists_ne e0
  have hez : e0 < z := lt_of_le_of_ne (heMin.2 hzC) hze.symm
  have hzB : z ∈ B := hCB ⟨hzC, hze⟩; have heE : e0 ∈ M.E := hC.subset_ground heMin.1
  have heB : e0 ∉ B := fun he_in ↦ hB.indep.not_dep (hC.dep.superset fun x hxC ↦ by
    rcases eq_or_ne x e0 with rfl | hxe <;> [exact he_in; exact hCB ⟨hxC, hxe⟩])
  have hsub : C \ {z} ⊆ insert e0 (B \ {z}) := fun x ⟨hxC, hxz⟩ ↦ by
    rcases eq_or_ne x e0 with rfl | hxe <;>
      [exact mem_insert x _; exact mem_insert_of_mem e0 ⟨hCB ⟨hxC, hxe⟩, hxz⟩]
  have he_ncl : e0 ∉ M.closure (B \ {z}) := fun hcl ↦ hB.indep.notMem_closure_sdiff_of_mem hzB
    (closure_insert_eq_of_mem_closure hcl ▸
      M.closure_subset_closure hsub (hC.mem_closure_sdiff_singleton_of_mem hzC))
  let B' : Set α := insert e0 (B \ {z})
  have hmin := hBmin B' (hfinB.mem_toFinset.mpr (hB.exchange_base_of_notMem_closure hzB he_ncl heE))
  have hflt : F B' = insert e0 ((F B).erase z) := by
    ext x; simp only [F, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, B', mem_insert_iff,
      mem_sdiff, mem_singleton_iff]
    exact ⟨fun ⟨hxE, h⟩ ↦ h.elim Or.inl fun ⟨hxB, hxz⟩ ↦ Or.inr ⟨hxz, hxE, hxB⟩,
      fun h ↦ h.elim (fun hx ↦ ⟨hx ▸ M.ground_finite.mem_toFinset.mpr heE, Or.inl hx⟩)
        fun ⟨hxz, hxE, hxB⟩ ↦ ⟨hxE, Or.inr ⟨hxB, hxz⟩⟩⟩
  have hlt_idx : idx e0 < idx z := Finset.card_lt_card ⟨fun _ hy ↦ Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hy).1, (Finset.mem_filter.mp hy).2.trans hez⟩, fun hsub ↦
      lt_irrefl e0 (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr
        ⟨M.ground_finite.mem_toFinset.mpr heE, hez⟩))).2⟩
  have hsumB : idx z + ∑ x ∈ (F B).erase z, idx x = wt B := Finset.add_sum_erase (F B) idx
    (Finset.mem_filter.mpr ⟨M.ground_finite.mem_toFinset.mpr (hB.subset_ground hzB), hzB⟩)
  have hsumB' : wt B' = idx e0 + ∑ x ∈ (F B).erase z, idx x := by
    change ∑ x ∈ F B', idx x = _; rw [hflt, Finset.sum_insert (by simp [F, heB])]
  omega

/-- Binomial lower bound `M.rank.choose k ≤ M.unsignedWhitneyFirst k` for loopless finite `M`. -/
theorem choose_le_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless]
    {k : ℕ} (hk : k ≤ M.rank) : (M.rank.choose k : ℤ) ≤ M.unsignedWhitneyFirst k := by
  classical
  let _ : LinearOrder α := linearOrderOfSTO WellOrderingRel
  rw [unsignedWhitneyFirst_eq_ncard_isNBC M hk]
  obtain ⟨B, hB, hBNBC⟩ := exists_isBase_isNBC M
  have hBfin : B.Finite := M.set_finite B hB.subset_ground
  have hle : (hBfin.toFinset.powersetCard k).card ≤
      {I : Set α | M.IsNBC I ∧ I.ncard = k}.ncard := by
    rw [← ncard_coe_finset, ← Set.ncard_image_of_injective _ fun _ _ h ↦ Finset.coe_inj.mp h]
    exact ncard_le_ncard (by
      rintro _ ⟨s, hs, rfl⟩; obtain ⟨hsB, hsc⟩ := Finset.mem_powersetCard.mp hs
      exact ⟨hBNBC.subset (hBfin.coe_toFinset ▸ Finset.coe_subset.mpr hsB),
        by rw [ncard_coe_finset, hsc]⟩)
      (M.ground_finite.powerset.subset fun _ hI ↦ hI.1.subset_ground)
  rwa [Finset.card_powersetCard, ← ncard_eq_toFinset_card B hBfin, hB.ncard_eq_rank,
    ← Nat.cast_le (α := ℤ)] at hle

/-- Strict positivity of `M.unsignedWhitneyFirst k` for a loopless finite matroid (`k ≤ M.rank`). -/
theorem unsignedWhitneyFirst_pos (M : Matroid α) [M.Finite] [M.Loopless]
    {k : ℕ} (hk : k ≤ M.rank) : 0 < M.unsignedWhitneyFirst k :=
  (Nat.cast_pos.mpr (Nat.choose_pos hk)).trans_le (choose_le_unsignedWhitneyFirst M hk)

/-- For any flats `G ≤ F` of `M`, the interval minor `(M ↾ F) ／ G` is loopless. -/
theorem minor_interval_loopless (M : Matroid α) {G F : M.Flat} (hGF : G ≤ F) :
    ((M ↾ (F : Set α)) ／ (G : Set α)).Loopless :=
  loopless_iff_forall_not_isLoop.mpr fun _ _ hloop ↦ by
    rw [contract_isLoop_iff_mem_closure, restrict_closure_eq _ hGF F.subset_ground, G.closure_coe,
      inter_eq_self_of_subset_left hGF] at hloop; exact hloop.2 hloop.1

/-- For any flats `G ≤ F` of a finite-rank matroid `M`, `(M ↾ F) ／ G` has rank `M.rk F - M.rk G`. -/
theorem minor_interval_rank (M : Matroid α) [RankFinite M] {G F : M.Flat} (hGF : G ≤ F) :
    ((M ↾ (F : Set α)) ／ (G : Set α)).rank = M.rk (F : Set α) - M.rk (G : Set α) := by
  have h1 := (M ↾ (F : Set α)).contract_rk_add_rk_eq (G : Set α) ((F : Set α) \ G)
  have := M.rk_mono hGF; rw [← rk_ground, contract_ground, restrict_ground_eq]
  rw [restrict_rk_eq M hGF, sdiff_union_of_subset hGF, restrict_rk_eq M Subset.rfl] at h1; omega

/-- Characterization of flats in `(M ↾ F) ／ G` for `G ≤ F`. -/
lemma minor_interval_isFlat_iff (M : Matroid α) {G F : M.Flat} (hGF : G ≤ F) {X : Set α} :
    ((M ↾ (F : Set α)) ／ (G : Set α)).IsFlat X ↔ X ⊆ (F : Set α) \ G ∧ M.IsFlat (X ∪ G) := by
  have hcl_eq {Y : Set α} (hY : Y ⊆ (F : Set α) \ G) :
      ((M ↾ (F : Set α)) ／ (G : Set α)).closure Y = M.closure (Y ∪ G) \ G := by
    have hYG : Y ∪ G ⊆ F := union_subset (hY.trans sdiff_subset) hGF
    rw [contract_closure_eq, restrict_closure_eq M hYG F.subset_ground,
      inter_eq_self_of_subset_left (F.closure_coe ▸ M.closure_subset_closure hYG)]
  refine ⟨fun hX ↦ ?_, fun ⟨hXFG, hFlat⟩ ↦ ?_⟩
  · have hXFG : X ⊆ (F : Set α) \ G := by
      simpa [contract_ground, restrict_ground_eq] using hX.subset_ground
    have hGcl : (G : Set α) ⊆ M.closure (X ∪ G) := by
      have h1 := M.closure_subset_closure (subset_union_right (s := X) (t := (G : Set α)))
      rwa [G.closure_coe] at h1
    exact ⟨hXFG, isFlat_iff_closure_eq.mpr
      (by rw [← sdiff_union_of_subset hGcl, ← hcl_eq hXFG, hX.closure])⟩
  · rw [isFlat_iff_closure_eq, hcl_eq hXFG, hFlat.closure]
    exact Set.ext fun _ ↦ ⟨fun ⟨hx, hxG⟩ ↦ hx.resolve_right hxG, fun hx ↦ ⟨Or.inl hx, (hXFG hx).2⟩⟩

/-- Order isomorphism `Set.Icc G F ≃o ((M ↾ F) ／ G).Flat` via `H ↦ H \ G` for flats `G ≤ F`. -/
def Flat.intervalOrderIsoMinorFlat (M : Matroid α) {G F : M.Flat} (hGF : G ≤ F) :
    Set.Icc G F ≃o ((M ↾ (F : Set α)) ／ (G : Set α)).Flat where
  toFun H := ⟨(H.val : Set α) \ G, (minor_interval_isFlat_iff M hGF).mpr
    ⟨sdiff_subset_sdiff_left H.property.2,
        (sdiff_union_of_subset H.property.1).symm ▸ H.val.isFlat⟩⟩
  invFun K := let hK := (minor_interval_isFlat_iff M hGF).mp K.isFlat
    ⟨⟨(K : Set α) ∪ G, hK.2⟩, subset_union_right, union_subset (hK.1.trans sdiff_subset) hGF⟩
  left_inv H := Subtype.ext <| SetLike.coe_injective <| sdiff_union_of_subset H.property.1
  right_inv K := SetLike.coe_injective <| by
    change (((K : Set α) ∪ G) \ G) = K; exact Set.ext fun _ ↦ ⟨fun ⟨hx, hxG⟩ ↦ hx.resolve_right hxG,
      fun hx ↦ ⟨Or.inl hx, (((minor_interval_isFlat_iff M hGF).mp K.isFlat).1 hx).2⟩⟩
  map_rel_iff' {H₁ H₂} := ⟨fun h ↦ by
    change (H₁.val : Set α) ⊆ H₂.val
    rw [← sdiff_union_of_subset H₁.property.1, ← sdiff_union_of_subset H₂.property.1]
    exact union_subset_union_left _ h, fun h ↦ sdiff_subset_sdiff_left h⟩

/-- Underlying set of the image of an interval flat under `Flat.intervalOrderIsoMinorFlat`. -/
@[simp, norm_cast, grind =] lemma Flat.coe_intervalOrderIsoMinorFlat_apply (M : Matroid α)
    {G F : M.Flat} (hGF : G ≤ F) (H : Set.Icc G F) :
    ((Flat.intervalOrderIsoMinorFlat M hGF H : ((M ↾ (F : Set α)) ／ (G : Set α)).Flat) : Set α) =
      (H.val : Set α) \ G := rfl

/-- Underlying set of the inverse image of a minor flat under `Flat.intervalOrderIsoMinorFlat`. -/
@[simp, norm_cast, grind =] lemma Flat.coe_intervalOrderIsoMinorFlat_symm_apply (M : Matroid α)
    {G F : M.Flat} (hGF : G ≤ F) (K : ((M ↾ (F : Set α)) ／ (G : Set α)).Flat) :
    (((Flat.intervalOrderIsoMinorFlat M hGF).symm K : Set.Icc G F).val : Set α) =
      (K : Set α) ∪ G := rfl

/-- **Rota's Sign Alternation**: `0 < (-1) ^ (M.rk F - M.rk G) * M.flatMobius G F` for `G ≤ F`. -/
theorem rota_flatMobius_sign_pos (M : Matroid α) [M.Finite] {G F : M.Flat} (hGF : G ≤ F) :
    0 < (-1 : ℤ) ^ (M.rk (F : Set α) - M.rk (G : Set α)) * M.flatMobius G F := by
  classical
  let N := (M ↾ (F : Set α)) ／ (G : Set α); have : N.Loopless := minor_interval_loopless M hGF
  let e := Flat.intervalOrderIsoMinorFlat M hGF
  have hbot : e ⟨G, le_rfl, hGF⟩ = ⊥ := SetLike.coe_injective <| by
    rw [Flat.coe_intervalOrderIsoMinorFlat_apply, Set.sdiff_self, bot_flat_coe_eq_empty]
  have htop : e ⟨F, hGF, le_rfl⟩ = ⊤ := SetLike.coe_injective <| by
    rw [Flat.coe_intervalOrderIsoMinorFlat_apply, Flat.coe_top, contract_ground, restrict_ground_eq]
  rw [flatMobius_eq_mu M G F,
    ← IncidenceAlgebra.mu_subtype (s := Set.Icc G F) ⟨G, le_rfl, hGF⟩ ⟨F, hGF, le_rfl⟩,
    ← e.mu_map, hbot, htop, ← flatMobius_eq_mu N ⊥ ⊤, ← minor_interval_rank M hGF,
    ← whitneyFirst_rank N, ← unsignedWhitneyFirst_def N]; exact unsignedWhitneyFirst_pos N le_rfl

/-- Every interval `G ≤ F` in the flat lattice of a finite matroid has nonzero Möbius value. -/
theorem flatMobius_ne_zero_of_le (M : Matroid α) [M.Finite] {G F : M.Flat} (hGF : G ≤ F) :
    M.flatMobius G F ≠ 0 := right_ne_zero_of_mul (rota_flatMobius_sign_pos M hGF).ne'
end MobiusAndRota
/-! ### 4. Reduced Characteristic Coefficients, Crapo's Beta, and Rank-`≤ 3` Log-Concavity -/
section ReducedCharAndLowRank
variable {α : Type*} {M : Matroid α}
/-- For every finite matroid `M` with `1 ≤ M.rank`, `χ_M(1) = 0`. -/
theorem eval_one_charPoly_eq_zero (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    M.charPoly.eval 1 = 0 := by
  by_cases hL : M.Loopless
  · classical
    have hne : (⊥ : M.Flat) ≠ ⊤ := fun h ↦ by
      have h0 := rk_bot_flat M; rw [h, Flat.coe_top, rk_ground] at h0; omega
    have hfinF : (univ : Set M.Flat).Finite := Set.toFinite _
    rw [charPoly_eq_finsum_flat M, ← finsum_mem_univ, finsum_mem_eq_finite_toFinset_sum _ hfinF,
      ← coe_evalRingHom, map_sum, show hfinF.toFinset = Finset.Icc (⊥ : M.Flat) ⊤ by ext F; simp,
      Finset.sum_congr rfl (g := fun F ↦ M.flatMobius ⊥ F) (fun _ _ ↦ by simp),
      sum_Icc_flatMobius_right, ite_eq_right hne]
  · rw [loopless_iff_forall_not_isLoop] at hL; push Not at hL
    obtain ⟨_, _, he⟩ := hL; rw [he.charPoly_eq_zero, eval_zero]

/-- When a finite matroid `M` has `1 ≤ M.rank`, `(X - 1)` divides `M.charPoly` in `ℤ[X]`. -/
theorem X_sub_one_dvd_charPoly (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    (X - 1) ∣ M.charPoly := by rw [← C_1, dvd_iff_isRoot]; exact eval_one_charPoly_eq_zero M hr

/-- Exact factorization `M.charPoly = (X - 1) * M.reducedCharPoly` whenever `1 ≤ M.rank`. -/
theorem charPoly_eq_X_sub_one_mul_reducedCharPoly (M : Matroid α) [M.Finite] (hr : 1 ≤ M.rank) :
    M.charPoly = (X - 1) * M.reducedCharPoly := by
  have hmon : (X - (1 : Polynomial ℤ)).Monic := by rw [← C_1]; exact monic_X_sub_C 1
  have hdiv := modByMonic_add_div M.charPoly (X - 1)
  rwa [(modByMonic_eq_zero_iff_dvd hmon).mpr (X_sub_one_dvd_charPoly M hr), zero_add,
    ← reducedCharPoly_def, eq_comm] at hdiv

private lemma natDegree_reducedCharPoly_le (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) : M.reducedCharPoly.natDegree ≤ d := by
  have hdeg : M.charPoly.natDegree ≤ d + 1 := natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
    rw [charPoly_eq_sum_whitneyFirst M, hd, finsetSum_coeff]
    refine Finset.sum_eq_zero fun k hk ↦ ?_; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_C_mul, coeff_X_pow, ite_eq_right (show n ≠ d + 1 - k by omega), mul_zero]
  have hmon : (X - (1 : Polynomial ℤ)).Monic := by rw [← C_1]; exact monic_X_sub_C 1
  rw [reducedCharPoly_def, natDegree_divByMonic _ hmon,
    show (X - (1 : Polynomial ℤ)) = X - C 1 by simp, natDegree_X_sub_C]; omega

private lemma coeff_charPoly_eq_sub_reduced [M.Finite] {n : ℕ} (hr : 1 ≤ M.rank) :
    M.charPoly.coeff n =
      (if n = 0 then 0 else M.reducedCharPoly.coeff (n - 1)) - M.reducedCharPoly.coeff n := by
  have h := congrArg (·.coeff n) (charPoly_eq_X_sub_one_mul_reducedCharPoly M hr)
  rw [sub_mul, one_mul, coeff_sub] at h
  rcases n with _ | m <;> [simpa [coeff_X_mul_zero] using h; simpa [coeff_X_mul] using h]

/-- At `k = 0`, `M.reducedCharCoeff 0 = 1` for any loopless finite matroid with `1 ≤ M.rank`. -/
@[simp] theorem reducedCharCoeff_zero (M : Matroid α) [M.Finite] [M.Loopless] (hr : 1 ≤ M.rank) :
    M.reducedCharCoeff 0 = 1 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr
  have hc := coeff_charPoly_eq_sub_reduced (M := M) (n := d + 1) hr
  have hl : M.charPoly.coeff (d + 1) = 1 := by
    simpa [hd] using coeff_charPoly_sub_eq_whitneyFirst M (Nat.zero_le M.rank)
  have hz := coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (natDegree_reducedCharPoly_le M hd))
  rw [hl, ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel, hz, sub_zero] at hc
  simp [reducedCharCoeff_of_rank_eq_succ hd, ← hc]

/-- Exact `WithBot ℕ` degree of `M.reducedCharPoly` when `M` is loopless of rank `d + 1`. -/
theorem degree_reducedCharPoly (M : Matroid α) [M.Finite] [M.Loopless] {d : ℕ}
    (hd : M.rank = d + 1) : M.reducedCharPoly.degree = (d : WithBot ℕ) :=
  le_antisymm (degree_le_of_natDegree_le (natDegree_reducedCharPoly_le M hd)) <|
    le_degree_of_ne_zero <| by
      have h0 := reducedCharCoeff_zero M (by omega)
      rw [reducedCharCoeff_of_rank_eq_succ hd, pow_zero, Nat.sub_zero, one_mul] at h0; omega

/-- Coefficient recurrence `w_k^+(M) = μ^k(M) + μ^{k - 1}(M)` (`1 ≤ k ≤ d`, `M.rank = d + 1`). -/
theorem unsignedWhitneyFirst_eq_add_reducedCharCoeff (M : Matroid α) [M.Finite] [M.Loopless]
    {d k : ℕ} (hd : M.rank = d + 1) (hk1 : 1 ≤ k) (hkd : k ≤ d) :
    M.unsignedWhitneyFirst k = M.reducedCharCoeff k + M.reducedCharCoeff (k - 1) := by
  have hc := coeff_charPoly_eq_sub_reduced (M := M) (n := d + 1 - k) (by omega)
  have hl : M.charPoly.coeff (d + 1 - k) = M.whitneyFirst k := by
    simpa [hd] using coeff_charPoly_sub_eq_whitneyFirst M (show k ≤ M.rank by omega)
  rw [hl, ite_eq_right (by omega), show d + 1 - k - 1 = d - k by omega,
    show d + 1 - k = d - (k - 1) by omega] at hc
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rw [unsignedWhitneyFirst_def, hc, reducedCharCoeff_of_rank_eq_succ hd,
    reducedCharCoeff_of_rank_eq_succ hd, Nat.add_sub_cancel, pow_succ]; ring

/-- Top Whitney-reduced identity `w_{d + 1}^+(M) = μ^d(M)` when `M.rank = d + 1`. -/
theorem unsignedWhitneyFirst_rank_eq_reducedCharCoeff (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1) : M.unsignedWhitneyFirst (d + 1) = M.reducedCharCoeff d := by
  have hc := coeff_charPoly_eq_sub_reduced (M := M) (n := 0) (by omega)
  have hl : M.charPoly.coeff 0 = M.whitneyFirst (d + 1) := by
    simpa [hd] using coeff_charPoly_sub_eq_whitneyFirst M hd.symm.le
  rw [hl, ite_eq_left rfl, zero_sub] at hc; rw [unsignedWhitneyFirst_def, hc,
    reducedCharCoeff_of_rank_eq_succ hd d, Nat.sub_self, pow_succ]; ring

/-- Alternating partial-sum formula `μ^k(M) = ∑_{j = 0}^k (-1)^{k - j} w_j^+(M)` (`k ≤ d`). -/
theorem reducedCharCoeff_eq_sum_unsignedWhitneyFirst (M : Matroid α) [M.Finite] [M.Loopless]
    {d k : ℕ} (hd : M.rank = d + 1) (hkd : k ≤ d) : M.reducedCharCoeff k =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * M.unsignedWhitneyFirst j := by
  induction k with
  | zero => simp [reducedCharCoeff_zero M (by omega)]
  | succ m ih =>
    have hrec := unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd (k := m + 1) (Nat.succ_pos m) hkd
    rw [Nat.add_sub_cancel] at hrec; rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
      show ∑ x ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m + 1 - x) * M.unsignedWhitneyFirst x =
        -(∑ x ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - x) * M.unsignedWhitneyFirst x) by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun x hx ↦ ?_
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
        rw [show m + 1 - x = (m - x) + 1 by omega, pow_succ]; ring, ← ih (by omega)]; linarith

/-- Signed partial-sum formula `μ^k(M) = (-1)^k * ∑_{j = 0}^k w_j(M)` (`k ≤ d`). -/
theorem reducedCharCoeff_eq_neg_one_pow_mul_sum_whitneyFirst (M : Matroid α) [M.Finite]
    [M.Loopless] {d k : ℕ} (hd : M.rank = d + 1) (hkd : k ≤ d) :
    M.reducedCharCoeff k = (-1 : ℤ) ^ k * ∑ j ∈ Finset.range (k + 1), M.whitneyFirst j := by
  rw [reducedCharCoeff_eq_sum_unsignedWhitneyFirst M hd hkd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [unsignedWhitneyFirst_def, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

private lemma aeval_one_sub_X_zero_derivative (f : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 0 f) =
      -((MvPolynomial.aeval ![1 - X, (0 : Polynomial ℤ)] f).derivative.eval 1) := by
  have hev (g) : (MvPolynomial.aeval ![1 - X, (0 : Polynomial ℤ)] g).eval 1 =
      MvPolynomial.eval ![0, 0] g := by induction g using MvPolynomial.induction_on with
    | C a => simp | add p q hp hq => simp [hp, hq] | mul_X p i hp => fin_cases i <;> simp [hp]
  induction f using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp only [map_add, eval_add, hp, hq]; ring
  | mul_X p i hp => fin_cases i <;> [simp [derivative_mul, hev, hp]; simp]

/-- **Crapo's Beta Evaluation**: `(-1)^d * M.reducedCharPoly.eval 1 = M.crapoBeta` (`|E| ≥ 2`). -/
theorem neg_one_pow_mul_eval_one_reducedCharPoly_eq_crapoBeta (M : Matroid α) [M.Finite] {d : ℕ}
    (hd : M.rank = d + 1) (hcard : 2 ≤ M.E.ncard) :
    (-1 : ℤ) ^ d * M.reducedCharPoly.eval 1 = M.crapoBeta := by
  have : M.Nonempty := ⟨nonempty_of_ncard_ne_zero (by omega)⟩
  have hderiv1 : M.charPoly.derivative.eval 1 = M.reducedCharPoly.eval 1 := by
    simpa [derivative_mul] using congrArg (fun p : Polynomial ℤ ↦ p.derivative.eval 1)
      (charPoly_eq_X_sub_one_mul_reducedCharPoly M (by omega))
  have hcrapo := M.coeff_X_zero_tuttePoly_eq_crapoBeta
  rw [show M.tuttePoly.coeff (Finsupp.single 0 1) =
      MvPolynomial.eval ![0, 0] (MvPolynomial.pderiv 0 M.tuttePoly) by
    rw [show (![0, 0] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> rfl, MvPolynomial.eval_zero,
      MvPolynomial.constantCoeff_eq, MvPolynomial.coeff_pderiv]; simp,
    aeval_one_sub_X_zero_derivative] at hcrapo
  rw [← hderiv1, M.charPoly_eq_aeval_tuttePoly, hd,
    show (-1 : Polynomial ℤ) ^ (d + 1) = C ((-1 : ℤ) ^ (d + 1)) by simp, derivative_C_mul,
    eval_C_mul, show (MvPolynomial.aeval ![1 - X, (0 : Polynomial ℤ)]
      M.tuttePoly).derivative.eval 1 = -M.crapoBeta by linarith,
    ← mul_assoc, ← pow_add, show d + (d + 1) = 2 * d + 1 by omega, pow_succ, pow_mul]; norm_num

private lemma pos_logConcave_isUnimodalFin {n : ℕ} {a : Fin (n + 1) → ℤ} (hpos : ∀ i, 0 < a i)
    (hlc : ∀ (k : ℕ) (hk : k + 2 < n + 1),
      a ⟨k, by omega⟩ * a ⟨k + 2, hk⟩ ≤ a ⟨k + 1, by omega⟩ ^ 2) : IsUnimodalFin a := by
  have hstep : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j + 1 < n + 1),
      a ⟨i + 1, by omega⟩ ≤ a ⟨i, by omega⟩ → a ⟨j + 1, hj⟩ ≤ a ⟨j, by omega⟩ := by
    intro i j hij; induction j, hij using Nat.le_induction with
    | base => exact fun _ h0 ↦ h0
    | succ k _ ih =>
      intro hj h0; have hk1 : k + 1 < n + 1 := by omega
      have := ih hk1 h0; have := hlc k hj; have := hpos ⟨k, by omega⟩
      have := hpos ⟨k + 1, hk1⟩; nlinarith
  obtain ⟨m, -, hm_max⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
  refine ⟨m, IsModeOfFin.of_adjacent ?_
    fun j hj hmj ↦ hstep m.val j.val hmj hj (hm_max ⟨m.val + 1, by omega⟩ (Finset.mem_univ _))⟩
  intro i hi him; by_contra! hgt
  have chain (r : ℕ) (hr : r < n + 1) (hir : i.val + 1 ≤ r) : a ⟨r, hr⟩ ≤ a ⟨i.val + 1, hi⟩ := by
    induction r, hir using Nat.le_induction with
    | base => exact le_rfl
    | succ s _ ih => exact (hstep i.val s (by omega) hr hgt.le).trans (ih (by omega))
  have : a m ≤ a ⟨i.val + 1, hi⟩ := chain m.val m.isLt (by omega)
  have := hm_max i (Finset.mem_univ i); omega

/-- `(1 + t)` transfer: log-concavity of `μ^k(M)` without internal zeros implies that of `w^+`. -/
theorem unsignedWhitneyFirst_logConcave_of_reducedCharCoeff (M : Matroid α) [M.Finite] [M.Loopless]
    {d : ℕ} (hd : M.rank = d + 1)
    (hno : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → k ≤ d →
      0 < M.reducedCharCoeff i → 0 < M.reducedCharCoeff k → 0 < M.reducedCharCoeff j)
    (hlc : ∀ k, k + 2 ≤ d → M.reducedCharCoeff k * M.reducedCharCoeff (k + 2) ≤
      M.reducedCharCoeff (k + 1) ^ 2) {k : ℕ} (hk : k + 2 ≤ d + 1) :
    M.unsignedWhitneyFirst k * M.unsignedWhitneyFirst (k + 2) ≤
      M.unsignedWhitneyFirst (k + 1) ^ 2 := by
  let μ := M.reducedCharCoeff
  have hpos : ∀ j ≤ d, 0 < μ j := fun j hj ↦ hno (Nat.zero_le j) hj le_rfl
    (by rw [reducedCharCoeff_zero M (by omega)]; omega)
    (unsignedWhitneyFirst_rank_eq_reducedCharCoeff M hd ▸ unsignedWhitneyFirst_pos M (by omega))
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · rw [unsignedWhitneyFirst_zero, zero_add, zero_add,
      unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd le_rfl (by omega), Nat.sub_self]
    have := hpos 0 (by omega); have := hpos 1 (by omega)
    rcases eq_or_lt_of_le (show 1 ≤ d by omega) with rfl | hd2
    · rw [unsignedWhitneyFirst_rank_eq_reducedCharCoeff M hd]; nlinarith
    · rw [unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd (by omega) (by omega)]
      have := hlc 0 (by omega); nlinarith
  · rw [unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd (k := k) hk_pos (by omega),
      unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd (k := k + 1) (by omega) (by omega),
      Nat.add_sub_cancel]; change _ ≤ (μ (k + 1) + μ k) ^ 2
    have hlc1 : μ (k - 1) * μ (k + 1) ≤ μ k ^ 2 := by
      simpa [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] using
        hlc (k - 1) (by omega)
    have := hpos k (by omega); have := hpos (k + 1) (by omega)
    rcases eq_or_lt_of_le hk with hk_top | hk_lt
    · rw [show k + 2 = d + 1 by omega, unsignedWhitneyFirst_rank_eq_reducedCharCoeff M hd,
        show d = k + 1 by omega]; nlinarith
    · rw [unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd (k := k + 2) (by omega) (by omega),
        show k + 2 - 1 = k + 1 by omega]
      have := hlc k (by omega); have := hpos (k + 2) (by omega)
      have : μ (k + 1) * (μ (k - 1) * μ (k + 2)) ≤ μ k * μ (k + 1) ^ 2 :=
        (by nlinarith : _ ≤ μ k ^ 2 * μ (k + 2)).trans (by nlinarith)
      have : μ (k - 1) * μ (k + 2) ≤ μ k * μ (k + 1) := by nlinarith
      nlinarith

/-- Unimodality transfer: log-concavity of `μ^k(M)` without internal zeros gives unimodal `w^+`. -/
theorem unsignedWhitneyFirst_isUnimodalFin_of_reducedCharCoeff (M : Matroid α) [M.Finite]
    [M.Loopless] {d : ℕ} (hd : M.rank = d + 1)
    (hno : ∀ ⦃i j k : ℕ⦄, i ≤ j → j ≤ k → k ≤ d →
      0 < M.reducedCharCoeff i → 0 < M.reducedCharCoeff k → 0 < M.reducedCharCoeff j)
    (hlc : ∀ k, k + 2 ≤ d → M.reducedCharCoeff k * M.reducedCharCoeff (k + 2) ≤
      M.reducedCharCoeff (k + 1) ^ 2) :
    IsUnimodalFin (fun i : Fin (d + 2) ↦ M.unsignedWhitneyFirst i.val) :=
  pos_logConcave_isUnimodalFin (fun i ↦ unsignedWhitneyFirst_pos M (show i.val ≤ M.rank by omega))
    fun k hk ↦ by
      dsimp only; exact unsignedWhitneyFirst_logConcave_of_reducedCharCoeff M hd hno hlc (by omega)

private lemma rk_one_iff_isAtom [RankFinite M] {P : M.Flat} :
    M.rk (P : Set α) = 1 ↔ IsAtom P := by
  rw [← bot_covBy_iff, covBy_iff_lt_covBy_grade (𝕆 := ℕ), Flat.grade_nat_eq_rk,
    Flat.grade_nat_eq_rk, rk_bot_flat, Nat.covBy_iff_add_one_eq, zero_add]
  exact ⟨fun h1 ↦ ⟨bot_lt_iff_ne_bot.mpr fun h0 ↦ by rw [h0, rk_bot_flat] at h1; omega, h1.symm⟩,
    (·.2.symm)⟩

private lemma flatMobius_bot_atom (M : Matroid α) [M.Finite] {P : M.Flat}
    (hP : M.rk (P : Set α) = 1) : M.flatMobius ⊥ P = -1 := by
  classical
  rw [flatMobius_eq_mu, IncidenceAlgebra.mu_eq_neg_one_of_covBy ℤ
    (bot_covBy_iff.mpr (rk_one_iff_isAtom.mp hP))]

private lemma unsignedWhitneyFirst_one_eq_whitneySecond (M : Matroid α) [M.Finite] :
    M.unsignedWhitneyFirst 1 = (M.whitneySecond 1 : ℤ) := by
  classical
  have hfin : {P : M.Flat | M.rk (P : Set α) = 1}.Finite := Set.toFinite _
  rw [unsignedWhitneyFirst_def, pow_one, whitneyFirst_def, whitneySecond_def,
    finsum_mem_eq_finite_toFinset_sum _ hfin, ncard_eq_toFinset_card _ hfin,
    Finset.sum_congr rfl (fun P hP ↦ flatMobius_bot_atom M (hfin.mem_toFinset.mp hP)),
    Finset.sum_const, nsmul_eq_mul]; ring

private noncomputable def rkOneBelowFinset (M : Matroid α) [M.Finite] [DecidableEq M.Flat]
    (H : M.Flat) : Finset M.Flat :=
  let _ : DecidablePred (· ≤ H) := Classical.decPred _; (atomFinset M.Flat).filter (· ≤ H)

private lemma mem_rkOneBelowFinset [M.Finite] [DecidableEq M.Flat] {H P : M.Flat} :
    P ∈ rkOneBelowFinset M H ↔ P ≤ H ∧ M.rk (P : Set α) = 1 := by
  simp only [rkOneBelowFinset, Finset.mem_filter, mem_atomFinset, ← rk_one_iff_isAtom, and_comm]

private lemma flatMobius_bot_rk_two (M : Matroid α) [M.Finite] [DecidableEq M.Flat] {H : M.Flat}
    (hH : M.rk (H : Set α) = 2) : M.flatMobius ⊥ H = ((rkOneBelowFinset M H).card : ℤ) - 1 := by
  have hbotH : (⊥ : M.Flat) ≠ H := fun h ↦ by have h0 := rk_bot_flat M; rw [h, hH] at h0; omega
  have hnotMem : (⊥ : M.Flat) ∉ rkOneBelowFinset M H := by
    simp only [mem_rkOneBelowFinset, rk_bot_flat]; omega
  rw [flatMobius_eq_mu, IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hbotH,
    show Finset.Ico (⊥ : M.Flat) H = insert ⊥ (rkOneBelowFinset M H) by
      ext X; simp only [Finset.mem_Ico, Finset.mem_insert, mem_rkOneBelowFinset, bot_le, true_and]
      refine ⟨fun hXH ↦ ?_, fun h ↦ h.elim (fun hX ↦ hX ▸ bot_lt_iff_ne_bot.mpr hbotH.symm)
        fun ⟨hXH, h1⟩ ↦ lt_of_le_of_ne hXH fun hEq ↦ by rw [hEq, hH] at h1; omega⟩
      have hlt : M.rk (X : Set α) < 2 := by simpa [hH] using grade_strictMono (𝕆 := ℕ) hXH
      exact (show M.rk (X : Set α) = 0 ∨ M.rk (X : Set α) = 1 by omega).imp rk_flat_eq_zero_iff.mp
        (⟨hXH.le, ·⟩), Finset.sum_insert hnotMem, IncidenceAlgebra.mu_self,
    Finset.sum_congr rfl (g := fun _ ↦ (-1 : ℤ)) (fun P hP ↦ by
      rw [← flatMobius_eq_mu]; exact flatMobius_bot_atom M (mem_rkOneBelowFinset.mp hP).2),
    Finset.sum_const, nsmul_eq_mul]; ring

private lemma two_le_atoms_below_rk_two (M : Matroid α) [M.Finite] [DecidableEq M.Flat]
    {H : M.Flat} (hH : M.rk (H : Set α) = 2) : 2 ≤ (rkOneBelowFinset M H).card := by
  have hmu := rota_flatMobius_sign_pos M (bot_le : (⊥ : M.Flat) ≤ H)
  rw [hH, rk_bot_flat, Nat.sub_zero, flatMobius_bot_rk_two M hH] at hmu
  exact Nat.cast_le.mp (show (2 : ℤ) ≤ ((rkOneBelowFinset M H).card : ℤ) by linarith)

private lemma rk_sup_atoms (M : Matroid α) [M.Finite] {P Q : M.Flat}
    (hP : M.rk (P : Set α) = 1) (hQ : M.rk (Q : Set α) = 1) (hne : P ≠ Q) :
    M.rk ((P ⊔ Q : M.Flat) : Set α) = 2 := by
  have hcov : P ⋖ Q ⊔ P := covBy_sup_of_inf_covBy_left <| by
    rw [IsAtom.inf_eq_bot_of_ne (rk_one_iff_isAtom.mp hQ) (rk_one_iff_isAtom.mp hP) hne.symm,
      bot_covBy_iff, ← rk_one_iff_isAtom]; exact hQ
  have hgrade := hcov.grade ℕ; rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, hP,
    sup_comm, Nat.covBy_iff_add_one_eq] at hgrade; exact hgrade.symm

/-- For a loopless finite matroid `M` of rank `3`, `1 ≤ M.reducedCharCoeff 2`. -/
theorem one_le_reducedCharCoeff_two_of_rank_eq_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr : M.rank = 3) : 1 ≤ M.reducedCharCoeff 2 :=
  unsignedWhitneyFirst_rank_eq_reducedCharCoeff M (d := 2) hr ▸ unsignedWhitneyFirst_pos M hr.ge

/-- Sharp rank-`3` quadratic bound `2 * μ^2(M) ≤ μ^1(M) * (μ^1(M) - 1)` for loopless finite `M`. -/
theorem two_mul_reducedCharCoeff_two_le_of_rank_eq_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr : M.rank = 3) :
    2 * M.reducedCharCoeff 2 ≤ M.reducedCharCoeff 1 * (M.reducedCharCoeff 1 - 1) := by
  classical
  let A : Finset M.Flat := rkOneBelowFinset M (⊤ : M.Flat)
  let Hset : Finset M.Flat := (Finset.Icc (⊥ : M.Flat) ⊤).filter fun H ↦ M.rk (H : Set α) = 2
  let a : M.Flat → ℕ := fun H ↦ (rkOneBelowFinset M H).card
  have hAcard : (A.card : ℤ) = M.whitneySecond 1 := by
    have hfin : {P : M.Flat | M.rk (P : Set α) = 1}.Finite := Set.toFinite _
    rw [whitneySecond_def, ncard_eq_toFinset_card _ hfin, Nat.cast_inj]; congr 1
    ext P; simp [A, mem_rkOneBelowFinset, le_top]
  have hmu1 : M.reducedCharCoeff 1 = (A.card : ℤ) - 1 := by
    have h := unsignedWhitneyFirst_eq_add_reducedCharCoeff M (d := 2) hr le_rfl (by omega)
    rw [Nat.sub_self, reducedCharCoeff_zero M (by omega),
      unsignedWhitneyFirst_one_eq_whitneySecond M, ← hAcard] at h; linarith
  have hW1_ge : 3 ≤ A.card := by
    have h := choose_le_unsignedWhitneyFirst M (k := 1) (by omega)
    rw [hr, Nat.choose_one_right, unsignedWhitneyFirst_one_eq_whitneySecond M, ← hAcard] at h; omega
  obtain ⟨P₀, hP₀A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  have hP₀rk : M.rk (P₀ : Set α) = 1 := (mem_rkOneBelowFinset.mp hP₀A).2
  have hjoin_eq {P Q H : M.Flat} (hP : M.rk (P : Set α) = 1) (hQ : M.rk (Q : Set α) = 1)
      (hne : P ≠ Q) (hH : M.rk (H : Set α) = 2) (hPH : P ≤ H) (hQH : Q ≤ H) : P ⊔ Q = H :=
    by_contra fun hne_H ↦ by
      have hlt := grade_strictMono (𝕆 := ℕ) (lt_of_le_of_ne (sup_le hPH hQH) hne_H)
      rw [Flat.grade_nat_eq_rk, Flat.grade_nat_eq_rk, rk_sup_atoms M hP hQ hne, hH] at hlt; omega
  have hpair (n : ℕ) : ((n * n - n : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
    rw [Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul]; ring
  have hpairs_tot : ∑ H ∈ Hset, ((a H : ℤ) * ((a H : ℤ) - 1)) =
      (A.card : ℤ) * ((A.card : ℤ) - 1) := by
    have hmaps : ∀ p ∈ A.offDiag, (p.1 ⊔ p.2 : M.Flat) ∈ Hset := fun p hp ↦
      let ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, le_top⟩,
        rk_sup_atoms M (mem_rkOneBelowFinset.mp hp1).2 (mem_rkOneBelowFinset.mp hp2).2 hne⟩
    rw [← hpair A.card, ← Finset.offDiag_card, Finset.card_eq_sum_card_fiberwise hmaps,
      Nat.cast_sum]
    refine (Finset.sum_congr rfl fun H hH ↦ ?_).symm
    rw [show A.offDiag.filter (fun p ↦ p.1 ⊔ p.2 = H) = (rkOneBelowFinset M H).offDiag by
      ext ⟨P, Q⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, mem_rkOneBelowFinset, le_top,
        true_and, A]
      exact ⟨fun ⟨⟨hP, hQ, hne⟩, hs⟩ ↦ ⟨⟨hs ▸ le_sup_left, hP⟩, ⟨hs ▸ le_sup_right, hQ⟩, hne⟩,
        fun ⟨⟨hPH, hP⟩, ⟨hQH, hQ⟩, hne⟩ ↦
          ⟨⟨hP, hQ, hne⟩, hjoin_eq hP hQ hne (Finset.mem_filter.mp hH).2 hPH hQH⟩⟩,
      Finset.offDiag_card, hpair (a H)]
  have hlines_P0 : ∑ L ∈ Hset.filter (P₀ ≤ ·), ((a L : ℤ) - 1) = (A.card : ℤ) - 1 := by
    have hmaps : ∀ Q ∈ A.erase P₀, (P₀ ⊔ Q : M.Flat) ∈ Hset.filter (P₀ ≤ ·) := fun Q hQ ↦
      let ⟨hne, hQA⟩ := Finset.mem_erase.mp hQ
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨bot_le, le_top⟩,
        rk_sup_atoms M hP₀rk (mem_rkOneBelowFinset.mp hQA).2 hne.symm⟩, le_sup_left⟩
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega : 1 ≤ A.card), ← Finset.card_erase_of_mem hP₀A,
      Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
    refine (Finset.sum_congr rfl fun L hL ↦ ?_).symm; obtain ⟨hLH, hP₀L⟩ := Finset.mem_filter.mp hL
    have hP₀SL : P₀ ∈ rkOneBelowFinset M L := mem_rkOneBelowFinset.mpr ⟨hP₀L, hP₀rk⟩
    rw [show (A.erase P₀).filter (fun Q ↦ P₀ ⊔ Q = L) = (rkOneBelowFinset M L).erase P₀ by
      ext Q; simp only [Finset.mem_filter, Finset.mem_erase, mem_rkOneBelowFinset, le_top, A,
        true_and]
      exact ⟨fun ⟨⟨hne, hQ⟩, hs⟩ ↦ ⟨hne, hs ▸ le_sup_right, hQ⟩, fun ⟨hne, hQL, hQ⟩ ↦
        ⟨⟨hne, hQ⟩, hjoin_eq hP₀rk hQ hne.symm (Finset.mem_filter.mp hLH).2 hP₀L hQL⟩⟩,
      Finset.card_erase_of_mem hP₀SL, Nat.cast_sub (Finset.card_pos.mpr ⟨P₀, hP₀SL⟩), Nat.cast_one]
  have hweisner : M.reducedCharCoeff 2 =
      ∑ H ∈ Hset.filter (fun H ↦ ¬ P₀ ≤ H), ((a H : ℤ) - 1) := by
    have hw := IncidenceAlgebra.sum_filter_sup_eq_mu_eq_zero (𝕜 := ℤ) (d := (⊤ : M.Flat))
      (not_le_of_gt (rk_one_iff_isAtom.mp hP₀rk).bot_lt)
    simp_rw [← flatMobius_eq_mu M] at hw
    rw [show (Finset.Icc (⊥ : M.Flat) ⊤).filter (fun x : M.Flat ↦ x ⊔ P₀ = ⊤) =
          insert ⊤ (Hset.filter fun H ↦ ¬ P₀ ≤ H) by
        ext X; simp only [Finset.mem_filter, Finset.mem_Icc, bot_le, le_top, true_and,
          Finset.mem_insert, Hset]
        refine ⟨fun hs ↦ (eq_or_ne X ⊤).imp id fun hXt ↦ ⟨?_, fun h ↦ hXt (sup_eq_left.mpr h ▸ hs)⟩,
          fun h ↦ h.elim (· ▸ top_sup_eq P₀) fun ⟨hXrk, hnotle⟩ ↦ ?_⟩
        · have : M.rk (X : Set α) < 3 := by
            simpa [Flat.coe_top, rk_ground, hr] using
              grade_strictMono (𝕆 := ℕ) (lt_top_iff_ne_top.mpr hXt)
          have := M.rk_submod (X : Set α) (P₀ : Set α)
          have : M.rk ((X : Set α) ∪ P₀) = 3 := by
            rw [← rk_closure_eq, ← Flat.coe_sup, hs, Flat.coe_top, rk_ground, hr]
          omega
        · have : 2 < M.rk ((X ⊔ P₀ : M.Flat) : Set α) := by
            simpa [hXrk] using grade_strictMono (𝕆 := ℕ)
              (lt_of_le_of_ne le_sup_left fun hEq ↦ hnotle (le_sup_right.trans hEq.symm.le))
          have := M.rk_le_rank ((X ⊔ P₀ : M.Flat) : Set α); exact rk_flat_eq_rank_iff.mp (by omega),
      Finset.sum_insert (by simp [le_top]), Finset.sum_congr rfl fun H hH ↦
        flatMobius_bot_rk_two M (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2] at hw
    have : M.reducedCharCoeff 2 = -M.flatMobius ⊥ ⊤ := by
      rw [← unsignedWhitneyFirst_rank_eq_reducedCharCoeff M (d := 2) hr, show 2 + 1 = M.rank by
        omega, unsignedWhitneyFirst_def, whitneyFirst_rank, hr]; ring
    linarith
  have := Finset.sum_filter_add_sum_filter_not Hset (P₀ ≤ ·) (fun H ↦ (a H : ℤ) - 1)
  have : 2 * ∑ H ∈ Hset, ((a H : ℤ) - 1) ≤ ∑ H ∈ Hset, ((a H : ℤ) * ((a H : ℤ) - 1)) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun H hH ↦ ?_
    have : (2 : ℤ) ≤ a H := mod_cast two_le_atoms_below_rk_two M (Finset.mem_filter.mp hH).2
    nlinarith
  rw [hmu1]; linarith

/-- Unconditional strict positivity of `M.reducedCharCoeff k` (`k + 1 ≤ M.rank`) for rank `≤ 3`. -/
theorem reducedCharCoeff_pos_of_rank_le_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr1 : 1 ≤ M.rank) (hr3 : M.rank ≤ 3) {k : ℕ} (hk : k + 1 ≤ M.rank) :
    0 < M.reducedCharCoeff k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [reducedCharCoeff_zero M hr1]; omega
  · rcases (show M.rank = 2 ∨ M.rank = 3 by omega) with h2 | h3
    · exact unsignedWhitneyFirst_rank_eq_reducedCharCoeff M (d := 1) h2 ▸
        unsignedWhitneyFirst_pos M h2.ge
    · have hrec := unsignedWhitneyFirst_eq_add_reducedCharCoeff M (d := 2) h3 le_rfl (by omega)
      have hge := choose_le_unsignedWhitneyFirst M (k := 1) (by omega)
      rw [Nat.sub_self, reducedCharCoeff_zero M hr1] at hrec; rw [h3] at hge; norm_num at hge; omega
  · exact one_le_reducedCharCoeff_two_of_rank_eq_three M (by omega)

/-- Unconditional log-concavity of `M.reducedCharCoeff` for rank `1 ≤ M.rank ≤ 3`. -/
theorem reducedCharCoeff_logConcave_of_rank_le_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr1 : 1 ≤ M.rank) (hr3 : M.rank ≤ 3) {k : ℕ} (hk : k + 3 ≤ M.rank) :
    M.reducedCharCoeff k * M.reducedCharCoeff (k + 2) ≤ M.reducedCharCoeff (k + 1) ^ 2 := by
  obtain rfl : k = 0 := by omega
  rw [reducedCharCoeff_zero M hr1, one_mul, zero_add, zero_add]
  have := two_mul_reducedCharCoeff_two_le_of_rank_eq_three M (by omega)
  have := reducedCharCoeff_pos_of_rank_le_three M hr1 hr3 (k := 1) (by omega)
  have := reducedCharCoeff_pos_of_rank_le_three M hr1 hr3 (k := 2) (by omega); nlinarith

/-- Unconditional unimodality (`IsUnimodalFin`) of `(μ^0(M), …, μ^{r(M) - 1}(M))` for rank `≤ 3`. -/
theorem reducedCharCoeff_isUnimodalFin_of_rank_le_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr1 : 1 ≤ M.rank) (hr3 : M.rank ≤ 3) :
    IsUnimodalFin (fun i : Fin M.rank ↦ M.reducedCharCoeff i.val) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr1
  exact hd ▸ pos_logConcave_isUnimodalFin
    (fun i ↦ reducedCharCoeff_pos_of_rank_le_three M hr1 hr3 (by omega)) fun k hk ↦ by
      dsimp only; exact reducedCharCoeff_logConcave_of_rank_le_three M hr1 hr3 (by omega)

/-- Unconditional strict positivity of `M.unsignedWhitneyFirst k` for `1 ≤ M.rank ≤ 3`. -/
theorem unsignedWhitneyFirst_pos_of_rank_le_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr1 : 1 ≤ M.rank) (hr3 : M.rank ≤ 3) {k : ℕ} (hk : k ≤ M.rank) :
    0 < M.unsignedWhitneyFirst k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr1
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos; · simp
  rcases eq_or_lt_of_le hk with rfl | hk_lt
  · exact hd ▸ unsignedWhitneyFirst_rank_eq_reducedCharCoeff M hd ▸
      reducedCharCoeff_pos_of_rank_le_three M hr1 hr3 (by omega)
  · have := reducedCharCoeff_pos_of_rank_le_three M hr1 hr3 (k := k) (by omega)
    have := reducedCharCoeff_pos_of_rank_le_three M hr1 hr3 (k := k - 1) (by omega)
    rw [unsignedWhitneyFirst_eq_add_reducedCharCoeff M hd hk_pos (by omega)]; omega

/-- Unconditional log-concavity of `(w_0^+(M), …, w_{r(M)}^+(M))` for rank `1 ≤ M.rank ≤ 3`. -/
theorem unsignedWhitneyFirst_logConcave_of_rank_le_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr1 : 1 ≤ M.rank) (hr3 : M.rank ≤ 3) {k : ℕ} (hk : k + 2 ≤ M.rank) :
    M.unsignedWhitneyFirst k * M.unsignedWhitneyFirst (k + 2) ≤
      M.unsignedWhitneyFirst (k + 1) ^ 2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hr1
  exact unsignedWhitneyFirst_logConcave_of_reducedCharCoeff M hd
    (fun _ j _ _ _ hkd _ _ ↦ reducedCharCoeff_pos_of_rank_le_three M hr1 hr3 (by omega))
    (fun j hjd ↦ reducedCharCoeff_logConcave_of_rank_le_three M hr1 hr3 (by omega)) (hd ▸ hk)

/-- Unconditional unimodality (`IsUnimodalFin`) of `(w_0^+(M), …, w_{r(M)}^+(M))` for rank `≤ 3`. -/
theorem unsignedWhitneyFirst_isUnimodalFin_of_rank_le_three (M : Matroid α) [M.Finite] [M.Loopless]
    (hr1 : 1 ≤ M.rank) (hr3 : M.rank ≤ 3) :
    IsUnimodalFin (fun i : Fin (M.rank + 1) ↦ M.unsignedWhitneyFirst i.val) :=
  pos_logConcave_isUnimodalFin
    (fun i ↦ unsignedWhitneyFirst_pos_of_rank_le_three M hr1 hr3
        (Nat.lt_succ_iff.mp i.isLt)) fun _ _ ↦
      by dsimp only; exact unsignedWhitneyFirst_logConcave_of_rank_le_three M hr1 hr3 (by omega)
end ReducedCharAndLowRank
/-! ### 5. Uniform Matroid Computations and Non-Vacuity Witnesses (`U_{2,4}` and `U_{3,4}`) -/
section UniformWitnesses
private instance instLooplessUnif {k n : ℕ} [Fact (1 ≤ k)] : (unif k n).Loopless :=
  loopless_iff_forall_isNonloop.mpr fun _ _ ↦
    indep_singleton.mp ((unif_indep_iff.mpr (encard_singleton _ ▸ Nat.cast_le.mpr Fact.out)))

private lemma unif_isFlat_iff {k n : ℕ} (hkn : k ≤ n) {F : Set (Fin n)} :
    (unif k n).IsFlat F ↔ F.ncard < k ∨ F = univ := by
  refine ⟨fun hF ↦ (lt_or_ge F.ncard k).imp id fun hge ↦ ?_,
    fun h ↦ h.elim (fun hlt ↦ ?_) (· ▸ (unif k n).ground_isFlat)⟩
  · have hrk : (unif k n).rk F = (unif k n).rank := by
      rw [unif_rk_eq, unif_rank_eq, min_eq_right hge, min_eq_right hkn]
    have hsp := (corank_eq_zero_iff_spanning (subset_univ F)).mp (by rw [corank_def, hrk]; omega)
    rw [← hF.closure, hsp.closure_eq, unif_ground]
  · refine isFlat_iff_closure_eq.mpr (Subset.antisymm (fun x hx ↦ by_contra fun hxF ↦ ?_)
      ((unif k n).subset_closure F (subset_univ F)))
    have hind (S : Set (Fin n)) (hS : S.ncard ≤ k) : (unif k n).Indep S := by
      rw [unif_indep_iff, ← (Set.toFinite S).cast_ncard_eq]; exact Nat.cast_le.mpr hS
    exact (((hind F hlt.le).notMem_closure_iff_of_notMem hxF (mem_univ x)).mpr
      (hind _ (by rw [ncard_insert_of_notMem hxF (Set.toFinite F)]; exact hlt))) hx

private lemma unif_whitneySecond_of_lt {k n j : ℕ} (hkn : k ≤ n) (hjk : j < k) :
    (unif k n).whitneySecond j = n.choose j := by
  classical
  rw [whitneySecond_def, ← show ((Finset.univ : Finset (Fin n)).powersetCard j).card = n.choose j by
    rw [Finset.card_powersetCard, Finset.card_fin], ← ncard_coe_finset]
  refine BijOn.ncard_eq (f := fun F : (unif k n).Flat ↦ (F : Set (Fin n)).toFinset)
    ⟨fun F hF ↦ ?_, fun _ _ _ _ h ↦ SetLike.coe_injective (Set.toFinset_inj.mp h), fun s hs ↦ ?_⟩
  · have hrk : (unif k n).rk (F : Set (Fin n)) = j := hF; rw [unif_rk_eq] at hrk
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [← ncard_eq_toFinset_card']; omega⟩
  · have hscard : s.card = j := (Finset.mem_powersetCard.mp hs).2
    have hlt : (s : Set (Fin n)).ncard < k := by rw [ncard_coe_finset, hscard]; exact hjk
    refine ⟨⟨s, (unif_isFlat_iff hkn).mpr (Or.inl hlt)⟩, ?_, by simp⟩
    change (unif k n).rk (s : Set (Fin n)) = j; rw [unif_rk_eq, ncard_coe_finset, hscard]; omega

private lemma unif_eval {k : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) : (unif k 4).rank = k ∧
    (unif k 4).whitneySecond 1 = 4 ∧ (unif k 4).reducedCharCoeff 0 = 1 ∧
    (unif k 4).reducedCharCoeff 1 = 3 ∧ (unif k 4).unsignedWhitneyFirst 0 = 1 ∧
    (unif k 4).unsignedWhitneyFirst 1 = 4 ∧
    IsUnimodalFin (fun i : Fin (k + 1) ↦ (unif k 4).unsignedWhitneyFirst i.val) := by
  have : Fact (1 ≤ k) := ⟨by omega⟩
  have hr : (unif k 4).rank = k := by rw [unif_rank_eq, min_eq_right (by omega)]
  have hW1 : (unif k 4).whitneySecond 1 = 4 := unif_whitneySecond_of_lt (by omega) (by omega)
  have hw1 : (unif k 4).unsignedWhitneyFirst 1 = 4 := by
    rw [unsignedWhitneyFirst_one_eq_whitneySecond, hW1]; rfl
  have hmu0 : (unif k 4).reducedCharCoeff 0 = 1 := reducedCharCoeff_zero (unif k 4) (by omega)
  have hmu1 : (unif k 4).reducedCharCoeff 1 = 3 := by
    have h := unsignedWhitneyFirst_eq_add_reducedCharCoeff (unif k 4) (d := k - 1)
      (by omega) le_rfl (by omega)
    rw [Nat.sub_self, hmu0, hw1] at h; omega
  have huni := unsignedWhitneyFirst_isUnimodalFin_of_rank_le_three (unif k 4) (by omega) (by omega)
  rw [hr] at huni; exact ⟨hr, hW1, hmu0, hmu1, unsignedWhitneyFirst_zero _, hw1, huni⟩

/-- Concrete evaluation on `U_{2, 4}`: `W = (1, 4, 1)`, `w^+ = (1, 4, 3)`, `μ = (1, 3)`, `β = 2`. -/
theorem unif_two_four_whitney_witness :
    Nontrivial (Fin 4) ∧ (unif 2 4).rank = 2 ∧
      (unif 2 4).whitneySecond 0 = 1 ∧ (unif 2 4).whitneySecond 1 = 4 ∧
      (unif 2 4).whitneySecond 2 = 1 ∧ (unif 2 4).reducedCharCoeff 0 = 1 ∧
      (unif 2 4).reducedCharCoeff 1 = 3 ∧ (unif 2 4).unsignedWhitneyFirst 0 = 1 ∧
      (unif 2 4).unsignedWhitneyFirst 1 = 4 ∧ (unif 2 4).unsignedWhitneyFirst 2 = 3 ∧
      (unif 2 4).crapoBeta = 2 ∧
      IsUnimodalFin (fun i : Fin 3 ↦ (unif 2 4).unsignedWhitneyFirst i.val) := by
  have : Fact (1 ≤ 2) := ⟨by decide⟩; obtain ⟨hr, hW1, hmu0, hmu1, hw0, hw1, huni⟩ :=
    unif_eval (k := 2) le_rfl (by decide); exact ⟨inferInstance, hr, whitneySecond_zero _, hW1,
    by simpa [hr] using whitneySecond_rank (unif 2 4), hmu0, hmu1, hw0, hw1,
    unsignedWhitneyFirst_rank_eq_reducedCharCoeff (unif 2 4) (d := 1) hr ▸ hmu1,
    by rw [unif_crapoBeta (by decide) (by decide)]; decide, huni⟩

/-- Concrete evaluation on `U_{3, 4}`, attaining `2 * μ^2 = μ^1 * (μ^1 - 1)` (`μ = (1, 3, 3)`). -/
theorem unif_three_four_whitney_witness :
    Nontrivial (Fin 4) ∧ (unif 3 4).rank = 3 ∧
      (unif 3 4).whitneySecond 1 = 4 ∧ (unif 3 4).whitneySecond 2 = 6 ∧
      (unif 3 4).reducedCharCoeff 0 = 1 ∧ (unif 3 4).reducedCharCoeff 1 = 3 ∧
      (unif 3 4).reducedCharCoeff 2 = 3 ∧ 2 * (unif 3 4).reducedCharCoeff 2 =
        (unif 3 4).reducedCharCoeff 1 * ((unif 3 4).reducedCharCoeff 1 - 1) ∧
      (unif 3 4).unsignedWhitneyFirst 0 = 1 ∧ (unif 3 4).unsignedWhitneyFirst 1 = 4 ∧
      (unif 3 4).unsignedWhitneyFirst 2 = 6 ∧ (unif 3 4).unsignedWhitneyFirst 3 = 3 ∧
      (unif 3 4).crapoBeta = 1 ∧
      IsUnimodalFin (fun i : Fin 4 ↦ (unif 3 4).unsignedWhitneyFirst i.val) := by
  have : Fact (1 ≤ 3) := ⟨by decide⟩; obtain ⟨hr, hW1, hmu0, hmu1, hw0, hw1, huni⟩ :=
    unif_eval (k := 3) (by decide) le_rfl
  have hbeta : (unif 3 4).crapoBeta = 1 := by rw [unif_crapoBeta (by decide) (by decide)]; decide
  have heval1 := neg_one_pow_mul_eval_one_reducedCharPoly_eq_crapoBeta (unif 3 4) hr
    (by rw [unif_ground]; simp)
  have hmu2 : (unif 3 4).reducedCharCoeff 2 = 3 := by
    have hc := fun j ↦ reducedCharCoeff_of_rank_eq_succ hr j
    have hc2 := hc 0; have hc1 := hc 1; have hc0 := hc 2
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_reducedCharPoly_le (unif 3 4) hr)),
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at heval1
    norm_num [hmu0, hmu1, hbeta] at hc2 hc1 hc0 heval1; linarith
  exact ⟨inferInstance, hr, hW1, unif_whitneySecond_of_lt (by decide) (by decide), hmu0, hmu1,
    hmu2, by rw [hmu1, hmu2]; norm_num, hw0, hw1,
    by rw [unsignedWhitneyFirst_eq_add_reducedCharCoeff (unif 3 4) (d := 2) hr (by decide) le_rfl,
      hmu2, hmu1]; norm_num,
    unsignedWhitneyFirst_rank_eq_reducedCharCoeff (unif 3 4) (d := 2) hr ▸ hmu2, hbeta, huni⟩
end UniformWitnesses
end Matroid
