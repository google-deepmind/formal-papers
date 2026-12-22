module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.SimpleFactor

import Mathlib.Tactic.Positivity

/-!
# Rank Invariance, Canonical Trace, and Canonical Inner Product of Euclidean Jordan Algebras

Constancy of rank, canonical Jordan trace, and canonical trace inner-product characterization for
finite-dimensional Euclidean Jordan algebras over `ℝ` (Faraut–Korányi,
*Analysis on Symmetric Cones*, Chapters III–IV):

1. **Rank invariance**: every Jordan frame in a finite-dimensional Euclidean Jordan algebra `J`
   has the same cardinality `jordanRank J` (`jordanFrame_card_eq`, `jordanFrame_card_eq_rank`),
   proved by decomposing `J` into simple central factors and using constancy of `tr(L_c)` on each
   simple factor.
2. **Canonical trace**: `jordanTrace J : J →ₗ[ℝ] ℝ` is a Euclidean trace form
   (`isEuclideanTraceForm_jordanTrace`) that evaluates to `1` on every primitive idempotent
   (`jordanTrace_of_isPrimitiveIdempotent`) and sums spectral coefficients on every Jordan frame
   (`jordanTrace_sum_jordanFrame`).
3. **Canonical trace inner product**: `IsCanonicalTraceInner J` (`⟪x, y⟫_ℝ = jordanTrace (x * y)`)
   holds if and only if every primitive idempotent has unit norm
   (`isCanonicalTraceInner_iff_norm_primitive`).

## Main declarations

- `CommJordan.jordanRank`, `CommJordan.jordanFrame_card_eq`, `CommJordan.jordanFrame_card_eq_rank`,
  `CommJordan.exists_jordanFrame_rank`, `CommJordan.exists_jordanFrame_spectral_decomp_rank`
- `CommJordan.jordanTrace`, `CommJordan.jordanTrace_of_isPrimitiveIdempotent`,
  `CommJordan.jordanTrace_sum_jordanFrame`, `CommJordan.jordanTrace_one`,
  `CommJordan.isEuclideanTraceForm_jordanTrace`
- `CommJordan.IsCanonicalTraceInner`, `CommJordan.isCanonicalTraceInner_iff_norm_primitive`
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CommJordan

/-! ### 1. Rank constancy for simple and general Euclidean Jordan algebras -/

section RankConstancy

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- Given a central orthogonal decomposition `1 = ∑ k, z k`, every primitive idempotent `c : J`
lies in `peirceOne ℝ (z k)` for a unique index `k`. -/
theorem IsPrimitiveIdempotent.existsUnique_mem_peirceOne_central {m : ℕ} {z : Fin m → J}
    (hz : ∀ k, IsCentralIdempotent (z k)) (horth : Pairwise fun k₁ k₂ ↦ z k₁ * z k₂ = 0)
    (hsum : ∑ k, z k = 1) {c : J} (hc : IsPrimitiveIdempotent c) :
    ∃! k : Fin m, c ∈ peirceOne ℝ (z k) := by
  have hex : ∃ k : Fin m, c ∈ peirceOne ℝ (z k) := by
    by_contra h
    push Not at h
    have hall0 : ∀ k : Fin m, z k * c = 0 := fun k ↦ by
      rcases hc.mem_peirceOne_or_peirceZero_of_isCentral (hz k) with h1 | h0
      · exact absurd h1 (h k)
      · exact (mem_peirceZero_iff ℝ).mp h0
    have hc0 : c = 0 := by
      calc c = 1 * c := (one_mul c).symm
        _ = (∑ k, z k) * c := by rw [hsum]
        _ = ∑ k, z k * c := Finset.sum_mul _ _ _
        _ = 0 := Finset.sum_eq_zero fun k _ ↦ hall0 k
    exact hc.2.1 hc0
  obtain ⟨k, hk⟩ := hex
  refine ⟨k, hk, fun l hl ↦ ?_⟩
  by_contra hlk
  have h0 : z l * c = 0 := by
    calc z l * c = z l * (z k * c) := by rw [(mem_peirceOne_iff ℝ).mp hk]
      _ = (z l * z k) * c := (hz l).mul_mul_eq (z k) c
      _ = 0 * c := by rw [horth hlk]
      _ = 0 := zero_mul c
  rw [(mem_peirceOne_iff ℝ).mp hl] at h0
  exact hc.2.1 h0

/-- A primitive idempotent `c : J` lying in `peirceOne ℝ z` (for an idempotent `z`) is primitive
as an element of `PeirceOne hz`. -/
private lemma isPrimitiveIdempotent_peirceOne_of_mem {z c : J} {hz : IsIdempotentElem z}
    (hc : IsPrimitiveIdempotent c) (hmem : c ∈ peirceOne ℝ z) :
    IsPrimitiveIdempotent (⟨c, hmem⟩ : PeirceOne hz) := by
  refine ⟨?_, fun h0 ↦ hc.2.1 (congrArg PeirceOne.val h0), fun a b ha hb hab hadd ↦ ?_⟩
  · exact PeirceOne.ext hc.1.eq
  · have ha' : IsIdempotentElem a.val := by rw [IsIdempotentElem, ← PeirceOne.mul_val, ha.eq]
    have hb' : IsIdempotentElem b.val := by rw [IsIdempotentElem, ← PeirceOne.mul_val, hb.eq]
    have hab' : a.val * b.val = 0 := congrArg PeirceOne.val hab
    have hadd' : a.val + b.val = c := congrArg PeirceOne.val hadd
    rcases hc.2.2 a.val b.val ha' hb' hab' hadd' with h0 | h0
    · left; exact PeirceOne.ext h0
    · right; exact PeirceOne.ext h0

variable [FiniteDimensional ℝ J]

/-- In a simple finite-dimensional Euclidean Jordan algebra, any primitive idempotent `c` has
strictly positive operator trace `LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) > 0`. -/
theorem trace_mulLeft_pos_of_isPrimitive_simple (hS : IsSimpleEuclideanJordan J)
    {c : J} (hc : IsPrimitiveIdempotent c) :
    0 < LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) := by
  obtain ⟨r, ⟨F⟩⟩ := exists_jordanFrame (J := J)
  have hsum : ∑ i : Fin r, LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem i)) =
      (Module.finrank ℝ J : ℝ) := by
    have hL1 : LinearMap.mulLeft ℝ (1 : J) = (LinearMap.id : J →ₗ[ℝ] J) := by
      ext x; simp
    calc ∑ i : Fin r, LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem i))
        = LinearMap.trace ℝ J (∑ i : Fin r, LinearMap.mulLeft ℝ (F.idem i)) := by rw [map_sum]
      _ = LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (∑ i : Fin r, F.idem i)) := by
          congr 1; ext x; simp [Finset.sum_mul]
      _ = LinearMap.trace ℝ J (LinearMap.id : J →ₗ[ℝ] J) := by rw [F.sum_eq_one, hL1]
      _ = (Module.finrank ℝ J : ℝ) := LinearMap.trace_id ℝ J
  have hconst : ∑ i : Fin r, LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem i)) =
      (r : ℝ) * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) := by
    calc ∑ i : Fin r, LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem i))
        = ∑ _i : Fin r, LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) :=
          Finset.sum_congr rfl fun i _ ↦
            trace_mulLeft_eq_of_isPrimitive_simple hS (F.isPrimitive i) hc
      _ = (r : ℝ) * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hdim_pos : (0 : ℝ) < (Module.finrank ℝ J : ℝ) := by
    have : Nontrivial J := hS.1
    exact Nat.cast_pos.mpr Module.finrank_pos
  have hr_pos : 0 < (r : ℝ) := by
    by_contra h
    push Not at h
    have hr0 : r = 0 := by exact_mod_cast le_antisymm h (Nat.cast_nonneg r)
    subst hr0
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    linarith
  nlinarith

/-- In a simple finite-dimensional Euclidean Jordan algebra, any two Jordan frames have the same
cardinality. -/
private lemma jordanFrame_card_eq_simple (hS : IsSimpleEuclideanJordan J)
    {r₁ r₂ : ℕ} (F₁ : JordanFrame J r₁) (F₂ : JordanFrame J r₂) : r₁ = r₂ := by
  have hr₁_ne : r₁ ≠ 0 := by
    intro h0
    have h1 : (1 : J) = 0 := by
      have hs := F₁.sum_eq_one
      subst h0
      simpa using hs.symm
    have : Nontrivial J := hS.1
    exact one_ne_zero h1
  let i₀ : Fin r₁ := ⟨0, Nat.pos_of_ne_zero hr₁_ne⟩
  let c₀ : J := F₁.idem i₀
  have hc₀ : IsPrimitiveIdempotent c₀ := F₁.isPrimitive i₀
  have ht_pos : 0 < LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀) :=
    trace_mulLeft_pos_of_isPrimitive_simple hS hc₀
  have hframe_eq : ∀ {r : ℕ} (F : JordanFrame J r),
      (r : ℝ) * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀) = (Module.finrank ℝ J : ℝ) := by
    intro r F
    have hL1 : LinearMap.mulLeft ℝ (1 : J) = (LinearMap.id : J →ₗ[ℝ] J) := by
      ext x; simp
    calc (r : ℝ) * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀)
        = ∑ _i : Fin r, LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i : Fin r, LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (F.idem i)) :=
            Finset.sum_congr rfl fun i _ ↦
              (trace_mulLeft_eq_of_isPrimitive_simple hS (F.isPrimitive i) hc₀).symm
      _ = LinearMap.trace ℝ J (∑ i : Fin r, LinearMap.mulLeft ℝ (F.idem i)) := by rw [map_sum]
      _ = LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (∑ i : Fin r, F.idem i)) := by
            congr 1; ext x; simp [Finset.sum_mul]
      _ = LinearMap.trace ℝ J (LinearMap.id : J →ₗ[ℝ] J) := by rw [F.sum_eq_one, hL1]
      _ = (Module.finrank ℝ J : ℝ) := LinearMap.trace_id ℝ J
  have heq : (r₁ : ℝ) * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀) =
      (r₂ : ℝ) * LinearMap.trace ℝ J (LinearMap.mulLeft ℝ c₀) := by
    rw [hframe_eq F₁, hframe_eq F₂]
  have hcast : (r₁ : ℝ) = (r₂ : ℝ) := mul_right_cancel₀ (ne_of_gt ht_pos) heq
  exact_mod_cast hcast

/-- Restricting a Jordan frame `F` of `J` to a central factor `PeirceOne hz.1` yields a Jordan
frame of `PeirceOne hz.1` indexed by the elements of `F` lying in `peirceOne ℝ z`. -/
private noncomputable def jordanFrameRestrictCentral {z : J} (hz : IsCentralIdempotent z)
    {r : ℕ} (F : JordanFrame J r) [DecidablePred fun i : Fin r ↦ F.idem i ∈ peirceOne ℝ z] :
    JordanFrame (PeirceOne hz.1)
      (Finset.univ.filter fun i : Fin r ↦ F.idem i ∈ peirceOne ℝ z).card := by
  classical
  let S : Finset (Fin r) := Finset.univ.filter fun i : Fin r ↦ F.idem i ∈ peirceOne ℝ z
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine
    { idem := fun idx ↦ ⟨F.idem (e idx).val, (Finset.mem_filter.mp (e idx).property).2⟩
      isPrimitive := fun idx ↦
        isPrimitiveIdempotent_peirceOne_of_mem (F.isPrimitive (e idx).val)
          (Finset.mem_filter.mp (e idx).property).2
      orthogonal := fun i j hij ↦ by
        refine PeirceOne.ext ?_
        exact F.orthogonal (fun h ↦ hij (e.injective (Subtype.ext h)))
      sum_eq_one := by
        refine PeirceOne.ext ?_
        have hval : (∑ idx : Fin S.card,
            (⟨F.idem (e idx).val, (Finset.mem_filter.mp
                (e idx).property).2⟩ : PeirceOne hz.1)).val =
            ∑ i ∈ S, F.idem i := by
          have hsum_val : ∀ (s : Finset (Fin S.card)) (f : Fin S.card → PeirceOne hz.1),
              (∑ x ∈ s, f x).val = ∑ x ∈ s, (f x).val := by
            intro s f
            induction s using Finset.cons_induction with
            | empty => rfl
            | cons a s ha ih =>
              rw [Finset.sum_cons, Finset.sum_cons, PeirceOne.add_val, ih]
          rw [hsum_val]
          exact Equiv.sum_comp e (fun x : S ↦ F.idem x.val) |>.trans (Finset.sum_coe_sort S F.idem)
        rw [hval, PeirceOne.one_val]
        calc ∑ i ∈ S, F.idem i
            = ∑ i ∈ S, z * F.idem i :=
                Finset.sum_congr rfl fun i hi ↦
                  ((mem_peirceOne_iff ℝ).mp (Finset.mem_filter.mp hi).2).symm
          _ = ∑ i : Fin r, z * F.idem i := by
                refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_)
                have hnot1 : F.idem i ∉ peirceOne ℝ z := fun hmem ↦
                  hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩)
                rcases (F.isPrimitive i).mem_peirceOne_or_peirceZero_of_isCentral hz with h1 | h0
                · exact absurd h1 hnot1
                · exact (mem_peirceZero_iff ℝ).mp h0
          _ = z * ∑ i : Fin r, F.idem i := (Finset.mul_sum _ _ _).symm
          _ = z := by rw [F.sum_eq_one, mul_one] }

/-- **Constancy of Jordan rank**: any two Jordan frames in a finite-dimensional Euclidean Jordan
algebra have the same cardinality. -/
theorem jordanFrame_card_eq {r₁ r₂ : ℕ} (F₁ : JordanFrame J r₁) (F₂ : JordanFrame J r₂) :
    r₁ = r₂ := by
  classical
  obtain ⟨m, z, hz, hsimple, horth, hsum⟩ := exists_simple_central_decomp (J := J)
  have hpart : ∀ {r : ℕ} (F : JordanFrame J r),
      r = ∑ k : Fin m, (Finset.univ.filter fun i : Fin r ↦ F.idem i ∈ peirceOne ℝ (z k)).card := by
    intro r F
    let S : Fin m → Finset (Fin r) := fun k ↦
      Finset.univ.filter fun i : Fin r ↦ F.idem i ∈ peirceOne ℝ (z k)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) S := by
      intro k₁ _ k₂ _ hne
      change Disjoint (S k₁) (S k₂)
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hu := (F.isPrimitive i).existsUnique_mem_peirceOne_central hz horth hsum
      have hk₁ : F.idem i ∈ peirceOne ℝ (z k₁) := (Finset.mem_filter.mp hi₁).2
      have hk₂ : F.idem i ∈ peirceOne ℝ (z k₂) := (Finset.mem_filter.mp hi₂).2
      exact hne (hu.unique hk₁ hk₂)
    have hunion : Finset.univ.biUnion S = (Finset.univ : Finset (Fin r)) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, S, Finset.mem_filter]
      obtain ⟨k, hk, _⟩ := (F.isPrimitive i).existsUnique_mem_peirceOne_central hz horth hsum
      exact ⟨k, hk⟩
    calc r = (Finset.univ : Finset (Fin r)).card := (Finset.card_fin r).symm
      _ = (Finset.univ.biUnion S).card := by rw [hunion]
      _ = ∑ k : Fin m, (S k).card := Finset.card_biUnion hdisj
  rw [hpart F₁, hpart F₂]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact jordanFrame_card_eq_simple (hsimple k) (jordanFrameRestrictCentral (hz k) F₁)
    (jordanFrameRestrictCentral (hz k) F₂)

variable (J) in
/-- The **rank** of a finite-dimensional Euclidean Jordan algebra `J`, defined as the common
cardinality of all Jordan frames in `J`. -/
noncomputable def jordanRank : ℕ :=
  (exists_jordanFrame (J := J)).choose

/-- Every Jordan frame in `J` has cardinality equal to `jordanRank J`. -/
theorem jordanFrame_card_eq_rank {r : ℕ} (F : JordanFrame J r) : r = jordanRank J :=
  jordanFrame_card_eq F (exists_jordanFrame (J := J)).choose_spec.some

/-- Every finite-dimensional Euclidean Jordan algebra admits a Jordan frame of length
`jordanRank J`. -/
theorem exists_jordanFrame_rank : Nonempty (JordanFrame J (jordanRank J)) :=
  (exists_jordanFrame (J := J)).choose_spec

/-- A nontrivial finite-dimensional Euclidean Jordan algebra has positive rank. -/
theorem jordanRank_pos [Nontrivial J] : 0 < jordanRank J := by
  obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
  by_contra h
  push Not at h
  have hr0 : jordanRank J = 0 := Nat.eq_zero_of_le_zero h
  have h1 : (1 : J) = 0 := by
    have hemp : IsEmpty (Fin (jordanRank J)) := by rw [hr0]; infer_instance
    calc (1 : J) = ∑ i : Fin (jordanRank J), F.idem i := F.sum_eq_one.symm
      _ = 0 := Finset.sum_eq_zero fun i _ ↦ (hemp.false i).elim
  exact one_ne_zero h1

/-- **Spectral theorem at exact rank `jordanRank J`**: every element `x : J` admits a Jordan frame
`F : JordanFrame J (jordanRank J)` and real eigenvalues `α : Fin (jordanRank J) → ℝ` with
`x = ∑ i, α i • F.idem i`. -/
theorem exists_jordanFrame_spectral_decomp_rank (x : J) :
    ∃ (F : JordanFrame J (jordanRank J)) (α : Fin (jordanRank J) → ℝ),
      x = ∑ i, α i • F.idem i := by
  obtain ⟨r, F, α, hx⟩ := exists_jordanFrame_spectral_decomp x
  obtain rfl : r = jordanRank J := jordanFrame_card_eq_rank F
  exact ⟨F, α, hx.symm⟩

end RankConstancy

/-! ### 2. Canonical Jordan trace `jordanTrace` -/

section CanonicalTrace

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- Projection linear map `J →ₗ[ℝ] PeirceOne hz.1` sending `x ↦ ⟨z * x, ...⟩` for a central
idempotent `z`. -/
def projCentral {z : J} (hz : IsCentralIdempotent z) : J →ₗ[ℝ] PeirceOne hz.1 where
  toFun x := ⟨z * x, (mem_peirceOne_iff ℝ).mpr (by rw [hz.mul_mul_eq, hz.1.eq])⟩
  map_add' x y := PeirceOne.ext (mul_add z x y)
  map_smul' r x := PeirceOne.ext (mul_smul_comm r z x)

/-- `projCentral hz` is multiplicative on Jordan products. -/
theorem projCentral_mul {z : J} (hz : IsCentralIdempotent z) (x y : J) :
    projCentral hz (x * y) = projCentral hz x * projCentral hz y :=
  PeirceOne.ext (hz.mul_mul_self_eq x y)

/-- The `ℝ`-linear map `x ↦ LinearMap.mulLeft ℝ x` from `J` into `Module.End ℝ J`. -/
def mulLeftLinearMap (K : Type*) [EuclideanJordanAlgebra K] : K →ₗ[ℝ] Module.End ℝ K where
  toFun x := LinearMap.mulLeft ℝ x
  map_add' x y := by ext u; simp [add_mul]
  map_smul' r x := by ext u; simp [smul_mul_assoc]

/-- Evaluation of `mulLeftLinearMap`. -/
@[simp]
theorem mulLeftLinearMap_apply {K : Type*} [EuclideanJordanAlgebra K] (x : K) :
    mulLeftLinearMap K x = LinearMap.mulLeft ℝ x := rfl

/-- For any `x y z : J`, `LinearMap.trace ℝ J (LinearMap.mulLeft ℝ ((x * y) * z))` equals
`LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (x * (y * z)))`, because their difference is the
operator of an inner derivation `[L_x, L_z](y)`, whose `L` is the commutator `[[L_x, L_z], L_y]`
of trace zero. -/
theorem trace_mulLeft_assoc (x y z : J) :
    LinearMap.trace ℝ J (LinearMap.mulLeft ℝ ((x * y) * z)) =
      LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (x * (y * z))) := by
  let D : Module.End ℝ J := (TauCeti.jordanInnerDerivation ℝ x z : Module.End ℝ J)
  have hcomm : D * LinearMap.mulLeft ℝ y - LinearMap.mulLeft ℝ y * D =
      LinearMap.mulLeft ℝ (D y) := by
    have h := lie_jordanInnerDerivation_mulLeft ℝ x z y
    simpa only [Ring.lie_def] using h
  have htr0 : LinearMap.trace ℝ J (LinearMap.mulLeft ℝ (D y)) = 0 := by
    rw [← hcomm, map_sub, LinearMap.trace_mul_comm, sub_self]
  have hDy : D y = x * (y * z) - (x * y) * z := by
    simp only [D, TauCeti.jordanInnerDerivation_apply]
    rw [mul_comm z y, mul_comm z (x * y)]
  rw [hDy] at htr0
  have hsub : LinearMap.mulLeft ℝ (x * (y * z) - (x * y) * z) =
      LinearMap.mulLeft ℝ (x * (y * z)) - LinearMap.mulLeft ℝ ((x * y) * z) := by
    ext u; simp [sub_mul]
  rw [hsub, map_sub, sub_eq_zero] at htr0
  exact htr0.symm

variable [FiniteDimensional ℝ J]

/-- Canonical trace on a simple finite-dimensional Euclidean Jordan algebra `K`:
`(tr(L_{c₀}))⁻¹ • tr(L_x)` where `c₀` is any primitive idempotent of `K`. -/
noncomputable def simpleJordanTrace (K : Type*) [EuclideanJordanAlgebra K]
    [FiniteDimensional ℝ K] (hS : IsSimpleEuclideanJordan K) : K →ₗ[ℝ] ℝ :=
  let F : JordanFrame K (jordanRank K) := (exists_jordanFrame_rank (J := K)).some
  have : Nontrivial K := hS.1
  let c₀ : K := F.idem ⟨0, jordanRank_pos (J := K)⟩
  (LinearMap.trace ℝ K (LinearMap.mulLeft ℝ c₀))⁻¹ •
    (LinearMap.trace ℝ K).comp (mulLeftLinearMap K)

/-- On every primitive idempotent of a simple Euclidean Jordan algebra, `simpleJordanTrace`
evaluates to `1`. -/
theorem simpleJordanTrace_of_isPrimitive {K : Type*} [EuclideanJordanAlgebra K]
    [FiniteDimensional ℝ K] (hS : IsSimpleEuclideanJordan K)
    {c : K} (hc : IsPrimitiveIdempotent c) :
    simpleJordanTrace K hS c = 1 := by
  have : Nontrivial K := hS.1
  let F : JordanFrame K (jordanRank K) := (exists_jordanFrame_rank (J := K)).some
  let c₀ : K := F.idem ⟨0, jordanRank_pos (J := K)⟩
  have hc₀ : IsPrimitiveIdempotent c₀ := F.isPrimitive ⟨0, jordanRank_pos (J := K)⟩
  have ht_pos : 0 < LinearMap.trace ℝ K (LinearMap.mulLeft ℝ c₀) :=
    trace_mulLeft_pos_of_isPrimitive_simple hS hc₀
  have htr_eq : LinearMap.trace ℝ K (LinearMap.mulLeft ℝ c) =
      LinearMap.trace ℝ K (LinearMap.mulLeft ℝ c₀) :=
    trace_mulLeft_eq_of_isPrimitive_simple hS hc hc₀
  unfold simpleJordanTrace
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, mulLeftLinearMap_apply, smul_eq_mul]
  rw [htr_eq, inv_mul_cancel₀ (ne_of_gt ht_pos)]

/-- `simpleJordanTrace` is associative on Jordan products. -/
theorem simpleJordanTrace_assoc {K : Type*} [EuclideanJordanAlgebra K]
    [FiniteDimensional ℝ K] (hS : IsSimpleEuclideanJordan K) (x y z : K) :
    simpleJordanTrace K hS ((x * y) * z) = simpleJordanTrace K hS (x * (y * z)) := by
  unfold simpleJordanTrace
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, mulLeftLinearMap_apply, smul_eq_mul,
    trace_mulLeft_assoc]

variable (J) in
/-- The **canonical Jordan trace** `jordanTrace J : J →ₗ[ℝ] ℝ` of a finite-dimensional Euclidean
Jordan algebra `J`. It is the unique `ℝ`-linear functional evaluating to `1` on every primitive
idempotent (equivalently, summing the eigenvalues in any spectral decomposition). -/
noncomputable def jordanTrace : J →ₗ[ℝ] ℝ :=
  let decomp := exists_simple_central_decomp (J := J)
  let m := decomp.choose
  let hz := decomp.choose_spec.choose_spec.choose
  let hsimple := decomp.choose_spec.choose_spec.choose_spec.1
  ∑ k : Fin m, (simpleJordanTrace (PeirceOne (hz k).1) (hsimple k)).comp (projCentral (hz k))

/-- On every primitive idempotent `c : J`, the canonical trace evaluates to `1`. -/
theorem jordanTrace_of_isPrimitiveIdempotent {c : J} (hc : IsPrimitiveIdempotent c) :
    jordanTrace J c = 1 := by
  unfold jordanTrace
  set decomp := exists_simple_central_decomp (J := J)
  set m := decomp.choose
  set z := decomp.choose_spec.choose
  set hz := decomp.choose_spec.choose_spec.choose
  set hsimple := decomp.choose_spec.choose_spec.choose_spec.1
  set horth := decomp.choose_spec.choose_spec.choose_spec.2.1
  set hsum := decomp.choose_spec.choose_spec.choose_spec.2.2
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]
  obtain ⟨k₀, hk₀, hk₀_uniq⟩ := hc.existsUnique_mem_peirceOne_central hz horth hsum
  rw [Finset.sum_eq_single k₀]
  · have hproj : projCentral (hz k₀) c = ⟨c, hk₀⟩ :=
      PeirceOne.ext ((mem_peirceOne_iff ℝ).mp hk₀)
    rw [hproj]
    exact simpleJordanTrace_of_isPrimitive (hsimple k₀)
      (isPrimitiveIdempotent_peirceOne_of_mem hc hk₀)
  · intro k _ hkk₀
    have hnot1 : c ∉ peirceOne ℝ (z k) := fun hk ↦ hkk₀ (hk₀_uniq k hk)
    rcases hc.mem_peirceOne_or_peirceZero_of_isCentral (hz k) with h1 | h0
    · exact absurd h1 hnot1
    · have hproj0 : projCentral (hz k) c = 0 := PeirceOne.ext ((mem_peirceZero_iff ℝ).mp h0)
      rw [hproj0, map_zero]
  · intro hk; exact (hk (Finset.mem_univ k₀)).elim

/-- On any linear combination of a Jordan frame, `jordanTrace` sums the coefficients. -/
theorem jordanTrace_sum_jordanFrame {r : ℕ} (F : JordanFrame J r) (u : Fin r → ℝ) :
    jordanTrace J (∑ i, u i • F.idem i) = ∑ i, u i := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, jordanTrace_of_isPrimitiveIdempotent (F.isPrimitive i), smul_eq_mul, mul_one]

/-- The canonical trace of the identity element equals `jordanRank J`. -/
@[simp]
theorem jordanTrace_one : jordanTrace J 1 = (jordanRank J : ℝ) := by
  obtain ⟨F⟩ := exists_jordanFrame_rank (J := J)
  calc jordanTrace J 1
      = jordanTrace J (∑ i : Fin (jordanRank J), (1 : ℝ) • F.idem i) := by
          simp [F.sum_eq_one]
    _ = ∑ _i : Fin (jordanRank J), (1 : ℝ) := jordanTrace_sum_jordanFrame F (fun _ ↦ 1)
    _ = (jordanRank J : ℝ) := by simp

/-- The canonical trace `jordanTrace J` is a Euclidean trace form on `J`: it is associative
(`τ((x * y) * z) = τ(x * (y * z))`) and positive definite (`τ(x * x) ≥ 0`, with equality iff
`x = 0`). -/
theorem isEuclideanTraceForm_jordanTrace : IsEuclideanTraceForm (jordanTrace J) := by
  rw [isEuclideanTraceForm_iff, isAssocTraceForm_iff]
  refine ⟨fun x y z ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · unfold jordanTrace
    set decomp := exists_simple_central_decomp (J := J)
    set m := decomp.choose
    set hz := decomp.choose_spec.choose_spec.choose
    set hsimple := decomp.choose_spec.choose_spec.choose_spec.1
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, projCentral_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact simpleJordanTrace_assoc (hsimple k) _ _ _
  · obtain ⟨F, α, rfl⟩ := exists_jordanFrame_spectral_decomp_rank x
    have hsq : (∑ i, α i • F.idem i) * (∑ i, α i • F.idem i) =
        ∑ i, (α i * α i) • F.idem i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
      · intro j _ hji
        rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsq, jordanTrace_sum_jordanFrame]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (α i)
  · obtain ⟨F, α, rfl⟩ := exists_jordanFrame_spectral_decomp_rank x
    have hsq : (∑ i, α i • F.idem i) * (∑ i, α i • F.idem i) =
        ∑ i, (α i * α i) • F.idem i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
      · intro j _ hji
        rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsq, jordanTrace_sum_jordanFrame] at hx
    have hα0 : ∀ i, α i = 0 := fun i ↦ by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (α j))).mp hx
        i (Finset.mem_univ i)
      exact mul_self_eq_zero.mp h0
    simp [hα0]

end CanonicalTrace

/-! ### 3. Canonical trace inner product `IsCanonicalTraceInner` -/

section CanonicalTraceInner

variable (J : Type*) [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- A finite-dimensional Euclidean Jordan algebra `J` has the *canonical trace inner product* if
its inner product is induced by the canonical Jordan trace: `⟪x, y⟫_ℝ = jordanTrace J (x * y)`
for all `x y : J`. -/
class IsCanonicalTraceInner : Prop where
  /-- The inner product coincides with the canonical Jordan trace bilinear form. -/
  inner_eq_jordanTrace_mul : ∀ x y : J, ⟪x, y⟫_ℝ = jordanTrace J (x * y)

variable {J}

/-- Under `IsCanonicalTraceInner J`, the inner product with `1` is the canonical trace. -/
theorem inner_one_eq_jordanTrace [IsCanonicalTraceInner J] (x : J) :
    ⟪1, x⟫_ℝ = jordanTrace J x := by
  rw [IsCanonicalTraceInner.inner_eq_jordanTrace_mul, one_mul]

/-- Under `IsCanonicalTraceInner J`, every primitive idempotent has unit norm. -/
theorem norm_eq_one_of_isPrimitiveIdempotent [IsCanonicalTraceInner J]
    {c : J} (hc : IsPrimitiveIdempotent c) : ‖c‖ = 1 := by
  have hsq : ‖c‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, IsCanonicalTraceInner.inner_eq_jordanTrace_mul, hc.1.eq,
      jordanTrace_of_isPrimitiveIdempotent hc]
  nlinarith [norm_nonneg c]

/-- A finite-dimensional Euclidean Jordan algebra has the canonical trace inner product if and only
if every primitive idempotent has unit norm. -/
theorem isCanonicalTraceInner_iff_norm_primitive :
    IsCanonicalTraceInner J ↔ ∀ c : J, IsPrimitiveIdempotent c → ‖c‖ = 1 := by
  constructor
  · intro _ c hc; exact norm_eq_one_of_isPrimitiveIdempotent hc
  · intro hnorm
    refine ⟨fun x y ↦ ?_⟩
    have hdiag : ∀ z : J, ⟪z, z⟫_ℝ = jordanTrace J (z * z) := by
      intro z
      obtain ⟨F, α, rfl⟩ := exists_jordanFrame_spectral_decomp_rank z
      have hlhs : ⟪∑ i, α i • F.idem i, ∑ i, α i • F.idem i⟫_ℝ = ∑ i, α i * α i := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
            hnorm _ (F.isPrimitive i), one_pow, mul_one]
        · intro j _ hji
          rw [real_inner_smul_left, real_inner_smul_right, F.inner_idem_eq_zero_of_ne hji.symm,
            mul_zero, mul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      have hrhs : jordanTrace J ((∑ i, α i • F.idem i) * (∑ i, α i • F.idem i)) =
          ∑ i, α i * α i := by
        have hsq : (∑ i, α i • F.idem i) * (∑ i, α i • F.idem i) =
            ∑ i, (α i * α i) • F.idem i := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single i]
          · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
          · intro j _ hji
            rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rw [hsq, jordanTrace_sum_jordanFrame]
      rw [hlhs, hrhs]
    have hxy := hdiag (x + y)
    have hx := hdiag x
    have hy := hdiag y
    have h1 : ⟪x + y, x + y⟫_ℝ = ⟪x, x⟫_ℝ + 2 * ⟪x, y⟫_ℝ + ⟪y, y⟫_ℝ := by
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm y x]; ring
    have h2 : jordanTrace J ((x + y) * (x + y)) =
        jordanTrace J (x * x) + 2 * jordanTrace J (x * y) + jordanTrace J (y * y) := by
      rw [add_mul, mul_add, mul_add, mul_comm y x, map_add, map_add, map_add]; ring
    linarith

end CanonicalTraceInner

end CommJordan
