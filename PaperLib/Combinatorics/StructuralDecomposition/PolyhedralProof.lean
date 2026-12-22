module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralLens
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralReduction
public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralEmbedding
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Reidemeister-III Lens Drop and Steinitz Sufficiency

Completes the sufficiency direction of Steinitz's Polyhedral Realization Theorem:

1. **Reidemeister-III Case-0 Lens Drop** (`exists_lens_area_drop_or_strict`): performing a
   degree-$3$ vertex reduction (or dual face reduction) on an empty boundary triangle of an
   area-minimal medial lens `R` either strictly decreases the dart count `|D|` or keeps `|D|`
   fixed while strictly decreasing the minimal lens area.
2. **Lexicographic Induction & Steinitz Sufficiency** (`reducesToK4_of_polyhedralMap`,
   `isPolyhedralRealizable_of_isVertexConnected_three_and_isTopologicallyPlanar`): every
   combinatorial $3$-polyhedral map satisfies `ReducesToK4`, and every finite $3$-vertex-connected
   topologically planar simple graph is polyhedrally realizable.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralProof

open Equiv Equiv.Perm TauCeti

variable {D : Type} [Fintype D]

/-! ### 1. Local Helpers and Boolean Reidemeister-III Invariant -/

private theorem medialFaceRot_eq (M : PolyhedralMap D) (p : D × Bool) :
    medialFaceRot M p = medialInv M (medialRot M p) := rfl

private theorem regionCurvature_eq (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face)) :
    regionCurvature M R = ∑ f ∈ R, ((4 : ℤ) - (medialFaceSize M f : ℤ)) := rfl

private theorem medialRot_apply_cube (M : PolyhedralMap D) (p : D × Bool) :
    medialRot M ((medialRot M ^ 3) p) = p := by
  rw [← Perm.mul_apply, ← pow_succ', medialRot_pow_four, Perm.one_apply]

private theorem medialFaceSize_inl (M : PolyhedralMap D) (v : M.Vert) :
    medialFaceSize M (Sum.inl v) = M.degree v := rfl

private theorem medialFaceSize_inr (M : PolyhedralMap D) (f : M.Face) :
    medialFaceSize M (Sum.inr f) = M.faceSize f := rfl

private theorem two_mul_ncard_medVert (M : PolyhedralMap D)
    (P : dartVert (medialRot M) → Prop) :
    2 * ({v : dartVert (medialRot M) | P v} : Set _).ncard =
      ({e : D | P (dartVertMk (medialRot M) (e, false))} : Set D).ncard := by
  classical
  let : Fintype (dartVert (medialRot M)) := @Fintype.ofFinite _ (Quotient.finite _)
  rw [show ({v : dartVert (medialRot M) | P v} : Set _).ncard =
      (Finset.univ.filter fun v ↦ P v).card by
    rw [← Set.ncard_coe_finset]; congr 1; ext v; simp]
  rw [show ({e : D | P (dartVertMk (medialRot M) (e, false))} : Set D).ncard =
      (Finset.univ.filter fun e : D ↦ P (dartVertMk (medialRot M) (e, false))).card by
    rw [← Set.ncard_coe_finset]; congr 1; ext e; simp]
  have hfib : (Finset.univ.filter fun e : D ↦ P (dartVertMk (medialRot M) (e, false))).card =
      ∑ v ∈ Finset.univ.filter (fun v ↦ P v),
        ((Finset.univ.filter fun e : D ↦ P (dartVertMk (medialRot M) (e, false))).filter
          fun e ↦ dartVertMk (medialRot M) (e, false) = v).card :=
    Finset.card_eq_sum_card_fiberwise (f := fun e ↦ dartVertMk (medialRot M) (e, false))
      fun e he ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢; exact he
  rw [hfib]
  have heach : ∀ v ∈ Finset.univ.filter (fun v ↦ P v),
      ((Finset.univ.filter fun e : D ↦ P (dartVertMk (medialRot M) (e, false))).filter
        fun e ↦ dartVertMk (medialRot M) (e, false) = v).card = 2 := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨⟨e₀, b⟩, rfl⟩ := dartVert_exists_rep (medialRot M) v
    have hrep : dartVertMk (medialRot M) (e₀, b) = dartVertMk (medialRot M) (e₀, false) := by
      cases b
      · rfl
      · exact dartVertMk_apply (medialRot M) (e₀, false)
    rw [hrep] at hv ⊢
    have hset : ((Finset.univ.filter fun e : D ↦ P (dartVertMk (medialRot M) (e, false))).filter
        fun e ↦ dartVertMk (medialRot M) (e, false) = dartVertMk (medialRot M) (e₀, false)) =
        {e₀, M.inv e₀} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, dartVertMk_eq_iff, medialRot_sameCycle_iff]
      constructor
      · intro ⟨_, hsc⟩
        rcases hsc with h1 | h2
        · left; exact h1.symm
        · right; rw [← M.inv_inv e, h2]
      · rintro (rfl | rfl)
        · exact ⟨hv, Or.inl rfl⟩
        · have hmk : dartVertMk (medialRot M) (M.inv e₀, false) =
              dartVertMk (medialRot M) (e₀, false) :=
            dartVertMk_eq_iff.mpr ((medialRot_sameCycle_iff M).mpr (Or.inr (M.inv_inv e₀).symm))
          exact ⟨hmk ▸ hv, Or.inr (M.inv_inv e₀).symm⟩
    rw [hset, Finset.card_pair (M.inv_ne_self e₀).symm]
  rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]

private def medCornerB (a0 a1 a2 a3 : Bool) : Bool :=
  (a0 && !a1 && !a2 && !a3) || (!a0 && a1 && !a2 && !a3) ||
  (!a0 && !a1 && a2 && !a3) || (!a0 && !a1 && !a2 && a3)

private def medPinchB (a0 a1 a2 a3 : Bool) : Bool :=
  (a0 && !a1 && a2 && !a3) || (!a0 && a1 && !a2 && a3)

private def medReflexB (a0 a1 a2 a3 : Bool) : Bool :=
  (a0 && a1 && a2 && !a3) || (!a0 && a1 && a2 && a3) ||
  (a0 && !a1 && a2 && a3) || (a0 && a1 && !a2 && a3)

private theorem r3_bool_invariant (b0 b1 b2 : Bool)
    (hne : ¬ (b0 = b1 ∧ b1 = b2)) :
    let u0 := b0 && b2
    let u1 := b1 && b0
    let u2 := b2 && b1
    (medReflexB u0 false u1 b0 = false ∧
     medReflexB u1 false u2 b1 = false ∧
     medReflexB u2 false u0 b2 = false) ∧
    (medPinchB u0 false u1 b0 = false ∧
     medPinchB u1 false u2 b1 = false ∧
     medPinchB u2 false u0 b2 = false) ∧
    ((if medCornerB u0 false u1 b0 then (1 : ℕ) else 0) +
     (if medCornerB u1 false u2 b1 then 1 else 0) +
     (if medCornerB u2 false u0 b2 then 1 else 0) =
     (if medCornerB true b0 u0 b2 then 1 else 0) +
     (if medCornerB true b1 u1 b0 then 1 else 0) +
     (if medCornerB true b2 u2 b1 then 1 else 0)) ∧
    ((1 : ℤ) +
     (if u0 then 1 else 0) + (if u1 then 1 else 0) + (if u2 then 1 else 0) =
     (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0)) := by
  cases b0 <;> cases b1 <;> cases b2 <;> simp_all [medCornerB, medPinchB, medReflexB]

private theorem medVert_char_bool (M : PolyhedralMap D) (R : Finset (M.Vert ⊕ M.Face))
    (p : D × Bool) [Decidable (medialFaceOf M p ∈ R)]
    [Decidable (medialFaceOf M (medialRot M p) ∈ R)]
    [Decidable (medialFaceOf M ((medialRot M ^ 2) p) ∈ R)]
    [Decidable (medialFaceOf M ((medialRot M ^ 3) p) ∈ R)] :
    let a0 := decide (medialFaceOf M p ∈ R)
    let a1 := decide (medialFaceOf M (medialRot M p) ∈ R)
    let a2 := decide (medialFaceOf M ((medialRot M ^ 2) p) ∈ R)
    let a3 := decide (medialFaceOf M ((medialRot M ^ 3) p) ∈ R)
    (IsMedCorner M R (dartVertMk (medialRot M) p) ↔ medCornerB a0 a1 a2 a3 = true) ∧
    (IsMedPinch M R (dartVertMk (medialRot M) p) ↔ medPinchB a0 a1 a2 a3 = true) ∧
    (IsMedReflex M R (dartVertMk (medialRot M) p) ↔ medReflexB a0 a1 a2 a3 = true) := by
  have h := medVert_char_pred M R p
  dsimp only at h ⊢
  rw [h.1, h.2.2.1, h.2.2.2]
  by_cases h0 : medialFaceOf M p ∈ R <;>
    by_cases h1 : medialFaceOf M (medialRot M p) ∈ R <;>
    by_cases h2 : medialFaceOf M ((medialRot M ^ 2) p) ∈ R <;>
    by_cases h3 : medialFaceOf M ((medialRot M ^ 3) p) ∈ R <;>
    simp_all [medCornerB, medPinchB, medReflexB]

private theorem card_filter_six {α : Type*} [DecidableEq α]
    (x0 x1 x2 y0 y1 y2 : α) (P : α → Prop) [DecidablePred P]
    (hnd : [x0, x1, x2, y0, y1, y2].Nodup) :
    (({x0, x1, x2, y0, y1, y2} : Finset α).filter P).card =
      (if P x0 then 1 else 0) + (if P x1 then 1 else 0) + (if P x2 then 1 else 0) +
      (if P y0 then 1 else 0) + (if P y1 then 1 else 0) + (if P y2 then 1 else 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rw [Finset.card_filter,
    Finset.sum_insert (by simpa using hnd.1),
    Finset.sum_insert (by simpa using hnd.2.1),
    Finset.sum_insert (by simpa using hnd.2.2.1),
    Finset.sum_insert (by simpa using hnd.2.2.2.1),
    Finset.sum_insert (by simpa using hnd.2.2.2.2.1),
    Finset.sum_singleton]
  omega

/-! ### 2. Reidemeister-III Case-0 Lens Drop -/

private theorem exists_case0_lens_drop_vert (M : PolyhedralMap D)
    (h12 : 12 < Fintype.card D)
    {R : Finset (M.Vert ⊕ M.Face)} (hR : IsLens M R)
    {v₀ : M.Vert} (hv₀ : Sum.inl v₀ ∈ R) (hdeg : M.degree v₀ = 3)
    (hin : ∃ p : D × Bool, medialFaceOf M p = Sum.inl v₀ ∧ medialFaceOf M (medialInv M p) ∈ R)
    (hout : ∃ q : D × Bool, medialFaceOf M q = Sum.inl v₀ ∧ medialFaceOf M (medialInv M q) ∉ R) :
    (∃ (D' : Type) (_ : Fintype D') (M' : PolyhedralMap D'),
      Fintype.card D' < Fintype.card D ∧ IsDeg3Slice M'.dual M.dual) ∨
    (∃ (M' : PolyhedralMap D) (R' : Finset (M'.Vert ⊕ M'.Face)),
      IsDeg3Slice M'.dual M.dual ∧ IsLens M' R' ∧ R'.card < R.card) := by
  classical
  rcases hin with ⟨⟨d₀, b_in⟩, hpin, hpinR⟩
  cases b_in
  swap
  · simp [medialFaceOf_true] at hpin
  have hv₀_eq : M.vertOf d₀ = v₀ := by simpa [medialFaceOf_false] using hpin
  subst hv₀_eq
  let d : Fin 3 → D := fun i ↦ (M.rot ^ i.val) d₀
  let a : Fin 3 → D := fun i ↦ M.inv (d i)
  let u : Fin 3 → M.Vert := fun i ↦ M.vertOf (a i)
  let F : Fin 3 → M.Face := fun i ↦ M.faceOf (d i)
  by_cases htri : ∃ i : Fin 3, M.faceSize (F i) = 3
  · exact Or.inl (exists_deg3_reduction_strict M h12 d₀ hdeg htri)
  · right
    push Not at htri
    obtain ⟨M', eV, eF, hslice, hdeg_M', _, hfs_some, hd_M', ho_M'⟩ :=
      exists_deg3_reduction_case0 M h12 d₀ hdeg htri
    have hd_inj : Function.Injective d := deg3Dart_injective M d₀ hdeg
    have ha_inj : Function.Injective a := deg3Opp_injective M d₀ hdeg
    have hu_inj : Function.Injective u := deg3Nbr_injective M d₀ hdeg
    have hF_inj : Function.Injective F := deg3Face_injective M d₀ hdeg
    have hda_ne : ∀ i j : Fin 3, d i ≠ a j := deg3Dart_ne_opp M d₀
    have hu_ne_v₀ : ∀ i : Fin 3, u i ≠ M.vertOf d₀ := deg3Nbr_ne_center M d₀
    have ha_face : ∀ i : Fin 3, M.faceOf (a i) = F (i + 2) := fun i ↦ by
      have h1 := deg3Opp_faceOf M d₀ hdeg (i + 2)
      rwa [fin3_add2_add1] at h1
    -- Define the transferred region `R'` in `M'`.
    let R' : Finset (M'.Vert ⊕ M'.Face) :=
      (medAllFaces M').filter fun x' ↦
        match x' with
        | Sum.inl v' => Sum.inl (eV v').val ∈ R
        | Sum.inr f' => match eF f' with
          | none => false
          | some f => Sum.inr f ∈ R
    have hR'_inl : ∀ v' : M'.Vert, Sum.inl v' ∈ R' ↔ Sum.inl (eV v').val ∈ R := fun v' ↦ by
      simp [R', mem_medAllFaces]
    have hR'_inr_none : ∀ f' : M'.Face, eF f' = none → Sum.inr f' ∉ R' := fun f' hf' ↦ by
      simp [R', mem_medAllFaces, hf']
    have hR'_inr_some : ∀ (f' : M'.Face) (f : M.Face), eF f' = some f →
        (Sum.inr f' ∈ R' ↔ Sum.inr f ∈ R) := fun f' f hf' ↦ by
      simp [R', mem_medAllFaces, hf']
    -- Booleans `b i` for `F i ∈ R` are non-constant, and `u i ∈ R ↔ F i ∈ R ∧ F (i+2) ∈ R`.
    let b : Fin 3 → Bool := fun i ↦ decide (Sum.inr (F i) ∈ R)
    have hb_iff : ∀ i : Fin 3, b i = true ↔ Sum.inr (F i) ∈ R := fun i ↦ by simp [b]
    have hfaces_M : ∀ i : Fin 3,
        medialFaceOf M (d i, false) = Sum.inl (M.vertOf d₀) ∧
        medialFaceOf M (medialRot M (d i, false)) = Sum.inr (F i) ∧
        medialFaceOf M ((medialRot M ^ 2) (d i, false)) = Sum.inl (u i) ∧
        medialFaceOf M ((medialRot M ^ 3) (d i, false)) = Sum.inr (F (i + 2)) := fun i ↦ by
      refine ⟨?_, rfl, ?_, ?_⟩
      · rw [medialFaceOf_false]; exact congrArg Sum.inl (deg3Dart_vertOf M d₀ i)
      · rw [medialRot_pow_two, medialFaceOf_false]
      · rw [medialRot_pow_three, medialRot_inv_false, medialFaceOf_true]
        exact congrArg Sum.inr (ha_face i)
    have hno_ref : ∀ v, ¬ IsMedReflex M R v := (reflexCount_eq_zero_iff M R).mp hR.2.2.1.1
    have hno_pin : ∀ v, ¬ IsMedPinch M R v := (pinchCount_eq_zero_iff M R).mp hR.2.2.1.2
    have hu_mem : ∀ i : Fin 3,
        Sum.inl (u i) ∈ R ↔ Sum.inr (F i) ∈ R ∧ Sum.inr (F (i + 2)) ∈ R := by
      intro i
      have hchar := medVert_char_pred M R (d i, false)
      have href := hno_ref (dartVertMk (medialRot M) (d i, false))
      have hpin' := hno_pin (dartVertMk (medialRot M) (d i, false))
      dsimp only at hchar
      rw [hchar.2.2.2] at href
      rw [hchar.2.2.1] at hpin'
      obtain ⟨hf0, hf1, hf2, hf3⟩ := hfaces_M i
      rw [hf0, hf1, hf2, hf3] at href hpin'
      constructor
      · intro h2
        refine ⟨by_contra fun h1 ↦ ?_, by_contra fun h3 ↦ ?_⟩
        · by_cases h3 : Sum.inr (F (i + 2)) ∈ R
          · exact href (Or.inr (Or.inr (Or.inl ⟨hv₀, h1, h2, h3⟩)))
          · exact hpin' (Or.inl ⟨hv₀, h1, h2, h3⟩)
        · by_cases h1 : Sum.inr (F i) ∈ R
          · exact href (Or.inl ⟨hv₀, h1, h2, h3⟩)
          · exact hpin' (Or.inl ⟨hv₀, h1, h2, h3⟩)
      · rintro ⟨h1, h3⟩
        exact by_contra fun h2 ↦ href (Or.inr (Or.inr (Or.inr ⟨hv₀, h1, h2, h3⟩)))
    have hu_bool : ∀ i : Fin 3, decide (Sum.inl (u i) ∈ R) = (b i && b (i + 2)) := fun i ↦ by
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.and_eq_true, hb_iff]
      exact hu_mem i
    have hb_has_true : ∃ i : Fin 3, b i = true := by
      rw [medialFaceOf_medialInv, ← medialRot_pow_three] at hpinR
      have h3 : medialFaceOf M ((medialRot M ^ 3) (d₀, false)) = Sum.inr (F 2) := (hfaces_M 0).2.2.2
      rw [h3] at hpinR
      exact ⟨2, (hb_iff 2).mpr hpinR⟩
    have hb_has_false : ∃ j : Fin 3, b j = false := by
      rcases hout with ⟨⟨e, b_out⟩, hq, hqR⟩
      cases b_out
      swap
      · simp [medialFaceOf_true] at hq
      have hev : M.vertOf e = M.vertOf d₀ := by simpa [medialFaceOf_false] using hq
      obtain ⟨i, rfl⟩ := (vertOf_eq_deg3_iff M d₀ hdeg e).mp hev
      change medialFaceOf M (medialInv M (d i, false)) ∉ R at hqR
      rw [medialFaceOf_medialInv, ← medialRot_pow_three, (hfaces_M i).2.2.2] at hqR
      exact ⟨i + 2, by simp [b, hqR]⟩
    have hb_nc : ¬ (b 0 = b 1 ∧ b 1 = b 2) := fun ⟨h01, h12⟩ ↦ by
      rcases hb_has_true with ⟨i, hi⟩
      rcases hb_has_false with ⟨j, hj⟩
      have hall : ∀ k : Fin 3, b k = b 0 := fun k ↦ by fin_cases k <;> simp [h01, h12]
      rw [hall i] at hi; rw [hall j] at hj; rw [hi] at hj; cases hj
    have hr3 := r3_bool_invariant (b 0) (b 1) (b 2) hb_nc
    -- Four-face membership around `(d i, false)` in `M'`.
    have hfaces_M' : ∀ i : Fin 3,
        (medialFaceOf M' (d i, false) ∈ R' ↔ Sum.inl (u i) ∈ R) ∧
        (medialFaceOf M' (medialRot M' (d i, false)) ∉ R') ∧
        (medialFaceOf M' ((medialRot M' ^ 2) (d i, false)) ∈ R' ↔ Sum.inl (u (i + 1)) ∈ R) ∧
        (medialFaceOf M' ((medialRot M' ^ 3) (d i, false)) ∈ R' ↔ Sum.inr (F i) ∈ R) := fun i ↦ by
      obtain ⟨hinv, hv_d, hv_a, hf_d, hf_a⟩ := hd_M' i
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [medialFaceOf_false, hR'_inl, hv_d]
      · rw [medialRot_false, medialFaceOf_true]; exact hR'_inr_none _ hf_d
      · rw [medialRot_pow_two, hinv, medialFaceOf_false, hR'_inl, hv_a]
      · rw [medialRot_pow_three, medialRot_inv_false, hinv, medialFaceOf_true]
        exact hR'_inr_some _ _ hf_a
    -- For any `e` outside `{d i, a i}`, the 4 incident face memberships match between `M'` and `M`.
    have hother_4 : ∀ e : D, (∀ i : Fin 3, e ≠ d i ∧ e ≠ a i) →
        (medialFaceOf M' (e, false) ∈ R' ↔ medialFaceOf M (e, false) ∈ R) ∧
        (medialFaceOf M' (medialRot M' (e, false)) ∈ R' ↔
          medialFaceOf M (medialRot M (e, false)) ∈ R) ∧
        (medialFaceOf M' ((medialRot M' ^ 2) (e, false)) ∈ R' ↔
          medialFaceOf M ((medialRot M ^ 2) (e, false)) ∈ R) ∧
        (medialFaceOf M' ((medialRot M' ^ 3) (e, false)) ∈ R' ↔
          medialFaceOf M ((medialRot M ^ 3) (e, false)) ∈ R) := by
      intro e ho
      have ho_inv : ∀ i : Fin 3, M.inv e ≠ d i ∧ M.inv e ≠ a i := fun i ↦
        ⟨fun h ↦ (ho i).2 (by rw [← M.inv_inv e, h]),
         fun h ↦ (ho i).1 (by rw [← M.inv_inv e, h, M.inv_inv])⟩
      obtain ⟨hinv_e, hv_e, hf_e⟩ := ho_M' e ho
      obtain ⟨_, hv_ie, hf_ie⟩ := ho_M' (M.inv e) ho_inv
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [medialFaceOf_false, medialFaceOf_false, hR'_inl, hv_e]
      · rw [medialRot_false, medialRot_false, medialFaceOf_true, medialFaceOf_true]
        exact hR'_inr_some _ _ hf_e
      · rw [medialRot_pow_two, medialRot_pow_two, hinv_e, medialFaceOf_false,
          medialFaceOf_false, hR'_inl, hv_ie]
      · rw [medialRot_pow_three, medialRot_pow_three, medialRot_inv_false, medialRot_inv_false,
          hinv_e, medialFaceOf_true, medialFaceOf_true]
        exact hR'_inr_some _ _ hf_ie
    -- Match Corner/Pinch/Reflex on `M'` and `M` at `e ∉ T6`, and evaluate them on `d i`.
    have hother_v : ∀ e : D, (∀ i : Fin 3, e ≠ d i ∧ e ≠ a i) →
        (IsMedCorner M' R' (dartVertMk (medialRot M') (e, false)) ↔
          IsMedCorner M R (dartVertMk (medialRot M) (e, false))) ∧
        (IsMedPinch M' R' (dartVertMk (medialRot M') (e, false)) ↔
          IsMedPinch M R (dartVertMk (medialRot M) (e, false))) ∧
        (IsMedReflex M' R' (dartVertMk (medialRot M') (e, false)) ↔
          IsMedReflex M R (dartVertMk (medialRot M) (e, false))) := fun e ho ↦ by
      have h1 := medVert_char_pred M' R' (e, false)
      have h2 := medVert_char_pred M R (e, false)
      obtain ⟨m0, m1, m2, m3⟩ := hother_4 e ho
      dsimp only at h1 h2
      rw [h1.1, h2.1, h1.2.2.1, h2.2.2.1, h1.2.2.2, h2.2.2.2, m0, m1, m2, m3]
      exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
    have hdi_M' : ∀ i : Fin 3,
        (IsMedCorner M' R' (dartVertMk (medialRot M') (d i, false)) ↔
          medCornerB (b i && b (i + 2)) false (b (i + 1) && b i) (b i) = true) ∧
        (IsMedPinch M' R' (dartVertMk (medialRot M') (d i, false)) ↔
          medPinchB (b i && b (i + 2)) false (b (i + 1) && b i) (b i) = true) ∧
        (IsMedReflex M' R' (dartVertMk (medialRot M') (d i, false)) ↔
          medReflexB (b i && b (i + 2)) false (b (i + 1) && b i) (b i) = true) := fun i ↦ by
      have hb' := medVert_char_bool M' R' (d i, false)
      obtain ⟨m0, m1, m2, m3⟩ := hfaces_M' i
      have hd0 : decide (medialFaceOf M' (d i, false) ∈ R') = (b i && b (i + 2)) := by
        rw [← hu_bool i, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact m0
      have hd1 : decide (medialFaceOf M' (medialRot M' (d i, false)) ∈ R') = false :=
        decide_eq_false m1
      have hd2 : decide (medialFaceOf M' ((medialRot M' ^ 2) (d i, false)) ∈ R') =
          (b (i + 1) && b i) := by
        have hu1 := hu_bool (i + 1)
        rw [fin3_add1_add2] at hu1
        rw [← hu1, Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact m2
      have hd3 : decide (medialFaceOf M' ((medialRot M' ^ 3) (d i, false)) ∈ R') = b i := by
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, hb_iff]; exact m3
      dsimp only at hb'
      rwa [hd0, hd1, hd2, hd3] at hb'
    have hdi_M : ∀ i : Fin 3,
        IsMedCorner M R (dartVertMk (medialRot M) (d i, false)) ↔
          medCornerB true (b i) (b i && b (i + 2)) (b (i + 2)) = true := fun i ↦ by
      have hb' := (medVert_char_bool M R (d i, false)).1
      obtain ⟨f0, f1, f2, f3⟩ := hfaces_M i
      rw [f0, f1, f2, f3, decide_eq_true hv₀, hu_bool i] at hb'
      exact hb'
    -- Verify `reflexCount M' R' = 0` and `pinchCount M' R' = 0`.
    have hmk_a_M' : ∀ i : Fin 3,
        dartVertMk (medialRot M') (a (i + 1), false) =
          dartVertMk (medialRot M') (d i, false) := fun i ↦ by
      have h1 : M'.inv (d i) = a (i + 1) := (hd_M' i).1
      have h2 : (a (i + 1), false) = (medialRot M' ^ 2) (d i, false) := by
        rw [medialRot_pow_two, h1]
      rw [h2]
      exact dartVertMk_pow (medialRot M') 2 (d i, false)
    have hmk_a_M : ∀ i : Fin 3,
        dartVertMk (medialRot M) (a i, false) = dartVertMk (medialRot M) (d i, false) := fun i ↦ by
      have h2 : (a i, false) = (medialRot M ^ 2) (d i, false) := by
        rw [medialRot_pow_two]
      rw [h2]
      exact dartVertMk_pow (medialRot M) 2 (d i, false)
    have hzero_M' : ∀ (P' : dartVert (medialRot M') → Prop) (P : dartVert (medialRot M) → Prop),
        (∀ i : Fin 3, ¬ P' (dartVertMk (medialRot M') (d i, false))) →
        (∀ e : D, (∀ i : Fin 3, e ≠ d i ∧ e ≠ a i) →
          (P' (dartVertMk (medialRot M') (e, false)) ↔
            P (dartVertMk (medialRot M) (e, false)))) →
        (∀ v : dartVert (medialRot M), ¬ P v) →
        ∀ v' : dartVert (medialRot M'), ¬ P' v' := by
      intro P' P hdi hoth hP v'
      obtain ⟨⟨e, bb⟩, rfl⟩ := dartVert_exists_rep (medialRot M') v'
      have hrep : dartVertMk (medialRot M') (e, bb) = dartVertMk (medialRot M') (e, false) := by
        cases bb
        · rfl
        · exact dartVertMk_apply (medialRot M') (e, false)
      rw [hrep]
      by_cases hd' : ∃ i : Fin 3, e = d i
      · rcases hd' with ⟨i, rfl⟩; exact hdi i
      · by_cases ha' : ∃ i : Fin 3, e = a (i + 1)
        · rcases ha' with ⟨i, rfl⟩; rw [hmk_a_M' i]; exact hdi i
        · have ho : ∀ i : Fin 3, e ≠ d i ∧ e ≠ a i := fun i ↦
            ⟨fun h ↦ hd' ⟨i, h⟩, fun h ↦ ha' ⟨i + 2, by rwa [fin3_add2_add1]⟩⟩
          rw [hoth e ho]; exact hP _
    have href_M' : reflexCount M' R' = 0 :=
      (reflexCount_eq_zero_iff M' R').mpr <|
        hzero_M' (IsMedReflex M' R') (IsMedReflex M R)
          (fun i ↦ by rw [(hdi_M' i).2.2]; fin_cases i <;> simp [hr3.1])
          (fun e ho ↦ (hother_v e ho).2.2) hno_ref
    have hpin_M' : pinchCount M' R' = 0 :=
      (pinchCount_eq_zero_iff M' R').mpr <|
        hzero_M' (IsMedPinch M' R') (IsMedPinch M R)
          (fun i ↦ by rw [(hdi_M' i).2.1]; fin_cases i <;> simp [hr3.2.1])
          (fun e ho ↦ (hother_v e ho).2.1) hno_pin
    -- Verify `cornerCount M' R' = cornerCount M R` via the 2-to-1 fiber identity on `D`.
    have hcorn_eq : cornerCount M' R' = cornerCount M R := by
      have h2' := two_mul_ncard_medVert M' (IsMedCorner M' R')
      have h2 := two_mul_ncard_medVert M (IsMedCorner M R)
      rw [← cornerCount_def] at h2' h2
      let T6 : Finset D := {d 0, d 1, d 2, a 0, a 1, a 2}
      have hnd : [d 0, d 1, d 2, a 0, a 1, a 2].Nodup := by
        simp [hd_inj.ne, ha_inj.ne, hda_ne]
      have hsplit : ∀ (P : D → Prop),
          ({e : D | P e} : Set D).ncard =
            (T6.filter P).card + ((Finset.univ \ T6).filter P).card := fun P ↦ by
        rw [show ({e : D | P e} : Set D).ncard = (Finset.univ.filter P).card by
          rw [← Set.ncard_coe_finset]; congr 1; ext e; simp]
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter
          Finset.disjoint_sdiff)]
        congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff,
          Finset.mem_univ, true_and]
        tauto
      rw [hsplit] at h2' h2
      have hout_eq : ((Finset.univ \ T6).filter fun e : D ↦
            IsMedCorner M' R' (dartVertMk (medialRot M') (e, false))) =
          ((Finset.univ \ T6).filter fun e : D ↦
            IsMedCorner M R (dartVertMk (medialRot M) (e, false))) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, T6]
        constructor <;> rintro ⟨hnot, hc⟩
        · push Not at hnot
          have ho : ∀ i : Fin 3, e ≠ d i ∧ e ≠ a i := fun i ↦ by fin_cases i <;> tauto
          exact ⟨by push Not; exact hnot, (hother_v e ho).1.mp hc⟩
        · push Not at hnot
          have ho : ∀ i : Fin 3, e ≠ d i ∧ e ≠ a i := fun i ↦ by fin_cases i <;> tauto
          exact ⟨by push Not; exact hnot, (hother_v e ho).1.mpr hc⟩
      have hT6' := card_filter_six (d 0) (d 1) (d 2) (a 0) (a 1) (a 2)
        (fun e ↦ IsMedCorner M' R' (dartVertMk (medialRot M') (e, false))) hnd
      have hT6 := card_filter_six (d 0) (d 1) (d 2) (a 0) (a 1) (a 2)
        (fun e ↦ IsMedCorner M R (dartVertMk (medialRot M) (e, false))) hnd
      have ha0' : dartVertMk (medialRot M') (a 0, false) =
          dartVertMk (medialRot M') (d 2, false) := hmk_a_M' 2
      have ha1' : dartVertMk (medialRot M') (a 1, false) =
          dartVertMk (medialRot M') (d 0, false) := hmk_a_M' 0
      have ha2' : dartVertMk (medialRot M') (a 2, false) =
          dartVertMk (medialRot M') (d 1, false) := hmk_a_M' 1
      rw [ha0', ha1', ha2', (hdi_M' 0).1, (hdi_M' 1).1, (hdi_M' 2).1] at hT6'
      rw [hmk_a_M 0, hmk_a_M 1, hmk_a_M 2, hdi_M 0, hdi_M 1, hdi_M 2] at hT6
      have hT6_eq : (T6.filter fun e : D ↦
            IsMedCorner M' R' (dartVertMk (medialRot M') (e, false))).card =
          (T6.filter fun e : D ↦
            IsMedCorner M R (dartVertMk (medialRot M) (e, false))).card := by
        change ((({d 0, d 1, d 2, a 0, a 1, a 2} : Finset D).filter _).card) = _
        rw [hT6', hT6]
        have h2eq : ∀ a0 a1 a2 c0 c1 c2 : ℕ, a0 + a1 + a2 = c0 + c1 + c2 →
            a0 + a1 + a2 + a2 + a0 + a1 = c0 + c1 + c2 + c0 + c1 + c2 := by omega
        convert h2eq _ _ _ _ _ _ hr3.2.2.1 <;> rfl
      rw [hout_eq, hT6_eq] at h2'
      omega
    -- Bijection between `R'` and `R.erase (Sum.inl (M.vertOf d₀))` for area & curvature.
    let dropNone : M'.Vert ⊕ M'.Face → M.Vert ⊕ M.Face := fun x' ↦
      match x' with
      | Sum.inl v' => Sum.inl (eV v').val
      | Sum.inr f' => match eF f' with
        | none => Sum.inl (M.vertOf d₀)
        | some f => Sum.inr f
    have hbij_mem : ∀ x' ∈ R', dropNone x' ∈ R.erase (Sum.inl (M.vertOf d₀)) := by
      intro x' hx'
      cases x' with
      | inl v' =>
        rw [Finset.mem_erase]
        exact ⟨fun h ↦ (eV v').property (Sum.inl.inj h), (hR'_inl v').mp hx'⟩
      | inr f' =>
        cases hf' : eF f' with
        | none => exact absurd hx' (hR'_inr_none f' hf')
        | some f =>
          simp only [dropNone, hf', Finset.mem_erase, ne_eq, reduceCtorEq, not_false_eq_true,
            true_and]
          exact (hR'_inr_some f' f hf').mp hx'
    have hbij_inj : ∀ x₁ ∈ R', ∀ x₂ ∈ R', dropNone x₁ = dropNone x₂ → x₁ = x₂ := by
      intro x₁ hx₁ x₂ hx₂ hEq
      cases x₁ with
      | inl v₁ =>
        cases x₂ with
        | inl v₂ =>
          exact congrArg Sum.inl (eV.injective (Subtype.ext (Sum.inl.inj hEq)))
        | inr f₂ =>
          cases hf₂ : eF f₂ with
          | none => exact absurd hx₂ (hR'_inr_none f₂ hf₂)
          | some f => simp [dropNone, hf₂] at hEq
      | inr f₁ =>
        cases hf₁ : eF f₁ with
        | none => exact absurd hx₁ (hR'_inr_none f₁ hf₁)
        | some g₁ =>
          cases x₂ with
          | inl v₂ => simp [dropNone, hf₁] at hEq
          | inr f₂ =>
            cases hf₂ : eF f₂ with
            | none => exact absurd hx₂ (hR'_inr_none f₂ hf₂)
            | some g₂ =>
              simp only [dropNone, hf₁, hf₂, Sum.inr.injEq] at hEq
              exact congrArg Sum.inr (eF.injective (by rw [hf₁, hf₂, hEq]))
    have hbij_surj : ∀ y ∈ R.erase (Sum.inl (M.vertOf d₀)),
        ∃ x', ∃ (_ : x' ∈ R'), dropNone x' = y := by
      intro y hy
      rw [Finset.mem_erase] at hy
      cases y with
      | inl v =>
        have hne : v ≠ M.vertOf d₀ := fun h ↦ hy.1 (congrArg Sum.inl h)
        refine ⟨Sum.inl (eV.symm ⟨v, hne⟩), ?_, ?_⟩
        · rw [hR'_inl, Equiv.apply_symm_apply]; exact hy.2
        · simp [dropNone]
      | inr f =>
        refine ⟨Sum.inr (eF.symm (some f)), ?_, ?_⟩
        · rw [hR'_inr_some _ f (Equiv.apply_symm_apply _ _)]; exact hy.2
        · simp [dropNone]
    have hcard_lt : R'.card < R.card := by
      have hcard_eq : R'.card = (R.erase (Sum.inl (M.vertOf d₀))).card :=
        Finset.card_bij (fun x' _ ↦ dropNone x') hbij_mem hbij_inj hbij_surj
      rw [hcard_eq, Finset.card_erase_of_mem hv₀]
      have hpos : 0 < R.card := Finset.card_pos.mpr ⟨_, hv₀⟩
      omega
    -- Verify `regionCurvature M' R' = regionCurvature M R`.
    have hcurv_eq : regionCurvature M' R' = regionCurvature M R := by
      let Δc : M.Vert ⊕ M.Face → ℤ := fun x ↦
        (if x = Sum.inl (u 0) then -1 else 0) +
        (if x = Sum.inl (u 1) then -1 else 0) +
        (if x = Sum.inl (u 2) then -1 else 0) +
        (if x = Sum.inr (F 0) then 1 else 0) +
        (if x = Sum.inr (F 1) then 1 else 0) +
        (if x = Sum.inr (F 2) then 1 else 0)
      have hshift : ∀ x' ∈ R',
          ((4 : ℤ) - (medialFaceSize M' x' : ℤ)) =
            ((4 : ℤ) - (medialFaceSize M (dropNone x') : ℤ)) + Δc (dropNone x') := by
        intro x' hx'
        cases x' with
        | inl v' =>
          set z := eV v'
          have hv' : v' = eV.symm z := (Equiv.symm_apply_apply eV v').symm
          have hdrop : dropNone (Sum.inl (eV.symm z)) = Sum.inl z.val := by simp [dropNone]
          rw [hv', hdrop, medialFaceSize_inl, medialFaceSize_inl]
          by_cases hu' : ∃ i : Fin 3, z.val = u i
          · rcases hu' with ⟨i, hi⟩
            rw [(hdeg_M' z).1 i hi]
            have hΔ : Δc (Sum.inl z.val) = -1 := by
              rw [hi]; fin_cases i <;> simp [Δc, hu_inj.ne]
            rw [hΔ]; push_cast; omega
          · push Not at hu'
            rw [(hdeg_M' z).2 hu']
            have hΔ : Δc (Sum.inl z.val) = 0 := by simp [Δc, hu' 0, hu' 1, hu' 2]
            rw [hΔ]; omega
        | inr f' =>
          cases hf' : eF f' with
          | none => exact absurd hx' (hR'_inr_none f' hf')
          | some f =>
            have hf'_eq : f' = eF.symm (some f) := eF.injective (by simp [hf'])
            have hdrop : dropNone (Sum.inr (eF.symm (some f))) = Sum.inr f := by simp [dropNone]
            rw [hf'_eq, hdrop, medialFaceSize_inr, medialFaceSize_inr]
            by_cases hF' : ∃ i : Fin 3, f = F i
            · rcases hF' with ⟨i, hi⟩
              rw [(hfs_some f).1 i hi]
              have h3le : 3 ≤ M.faceSize f := M.three_le_faceSize f
              have hΔ : Δc (Sum.inr f) = 1 := by
                rw [hi]; fin_cases i <;> simp [Δc, hF_inj.ne]
              rw [hΔ, Nat.cast_sub (by omega)]; push_cast; omega
            · push Not at hF'
              rw [(hfs_some f).2 hF']
              have hΔ : Δc (Sum.inr f) = 0 := by simp [Δc, hF' 0, hF' 1, hF' 2]
              rw [hΔ]; omega
      rw [regionCurvature_eq, regionCurvature_eq]
      rw [Finset.sum_bij (g := fun x ↦ ((4 : ℤ) - (medialFaceSize M x : ℤ)) + Δc x)
        (fun x' _ ↦ dropNone x') hbij_mem hbij_inj hbij_surj hshift]
      rw [Finset.sum_add_distrib]
      have hR_split : ∑ x ∈ R, ((4 : ℤ) - (medialFaceSize M x : ℤ)) =
          1 + ∑ x ∈ R.erase (Sum.inl (M.vertOf d₀)), ((4 : ℤ) - (medialFaceSize M x : ℤ)) := by
        rw [← Finset.add_sum_erase _ _ hv₀, medialFaceSize_inl, hdeg]; omega
      rw [hR_split]
      have hΔ_sum : ∑ x ∈ R.erase (Sum.inl (M.vertOf d₀)), Δc x = 1 := by
        simp only [Δc, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_erase,
          ne_eq, Sum.inl.injEq, reduceCtorEq, not_false_eq_true, true_and, hu_ne_v₀]
        have hu0 : (if Sum.inl (u 0) ∈ R then (-1 : ℤ) else 0) =
            -(if (b 0 && b 2) = true then (1 : ℤ) else 0) := by
          have h0 : (b 0 && b 2) = decide (Sum.inl (u 0) ∈ R) := (hu_bool 0).symm
          rw [h0]; by_cases h : Sum.inl (u 0) ∈ R <;> simp [h]
        have hu1 : (if Sum.inl (u 1) ∈ R then (-1 : ℤ) else 0) =
            -(if (b 1 && b 0) = true then (1 : ℤ) else 0) := by
          have h1 : (b 1 && b 0) = decide (Sum.inl (u 1) ∈ R) := (hu_bool 1).symm
          rw [h1]; by_cases h : Sum.inl (u 1) ∈ R <;> simp [h]
        have hu2 : (if Sum.inl (u 2) ∈ R then (-1 : ℤ) else 0) =
            -(if (b 2 && b 1) = true then (1 : ℤ) else 0) := by
          have h2 : (b 2 && b 1) = decide (Sum.inl (u 2) ∈ R) := (hu_bool 2).symm
          rw [h2]; by_cases h : Sum.inl (u 2) ∈ R <;> simp [h]
        have hf0 : (if Sum.inr (F 0) ∈ R then (1 : ℤ) else 0) =
            (if b 0 = true then (1 : ℤ) else 0) := by
          by_cases h : Sum.inr (F 0) ∈ R <;> simp [b, h]
        have hf1 : (if Sum.inr (F 1) ∈ R then (1 : ℤ) else 0) =
            (if b 1 = true then (1 : ℤ) else 0) := by
          by_cases h : Sum.inr (F 1) ∈ R <;> simp [b, h]
        have hf2 : (if Sum.inr (F 2) ∈ R then (1 : ℤ) else 0) =
            (if b 2 = true then (1 : ℤ) else 0) := by
          by_cases h : Sum.inr (F 2) ∈ R <;> simp [b, h]
        rw [hu0, hu1, hu2, hf0, hf1, hf2]
        have hsumZ : (1 : ℤ) +
            (if (b 0 && b 2) = true then (1 : ℤ) else 0) +
            (if (b 1 && b 0) = true then (1 : ℤ) else 0) +
            (if (b 2 && b 1) = true then (1 : ℤ) else 0) =
            (if b 0 = true then (1 : ℤ) else 0) +
            (if b 1 = true then (1 : ℤ) else 0) +
            (if b 2 = true then (1 : ℤ) else 0) := by
          convert hr3.2.2.2
        omega
      rw [hΔ_sum]; omega
    -- Assemble `IsLens M' R'`.
    have hR'_ne : R'.Nonempty := by
      rcases hb_has_true with ⟨i, hi⟩
      refine ⟨Sum.inr (eF.symm (some (F i))), ?_⟩
      rw [hR'_inr_some _ (F i) (Equiv.apply_symm_apply _ _)]
      exact (hb_iff i).mp hi
    have hR'_prop : R' ≠ medAllFaces M' := fun hEq ↦
      hR'_inr_none (eF.symm none) (Equiv.apply_symm_apply _ _) (hEq ▸ mem_medAllFaces M' _)
    have hR'_lens : IsLens M' R' :=
      ⟨hR'_ne, hR'_prop, ⟨href_M', hpin_M'⟩, hcorn_eq ▸ hR.2.2.2.1,
        by rw [hcurv_eq, hcorn_eq]; exact hR.2.2.2.2⟩
    exact ⟨M', R', hslice, hR'_lens, hcard_lt⟩

/-- **Reidemeister-III Lens Drop Theorem**: given an area-minimal medial lens `R` in a polyhedral
map `M` with `12 < Fintype.card D`, performing a degree-$3$ vertex reduction (or dual face
reduction) on an empty boundary triangle of `R` either strictly decreases the dart count `|D|` or
preserves `|D|` while producing a medial lens `R'` of strictly smaller area. -/
theorem exists_lens_area_drop_or_strict (M : PolyhedralMap D)
    (h12 : 12 < Fintype.card D)
    {R : Finset (M.Vert ⊕ M.Face)} (hR : IsLens M R)
    (hRmin : ∀ R' : Finset (M.Vert ⊕ M.Face), IsLens M R' → R.card ≤ R'.card) :
    (∃ (D' : Type) (_ : Fintype D') (M' : PolyhedralMap D'),
      Fintype.card D' < Fintype.card D ∧
      (IsDeg3Slice M'.dual M.dual ∨ IsDeg3Slice M'.dual M.dual.dual)) ∨
    (∃ (M' : PolyhedralMap D) (R' : Finset (M'.Vert ⊕ M'.Face)),
      (IsDeg3Slice M'.dual M.dual ∨ IsDeg3Slice M'.dual M.dual.dual) ∧
      IsLens M' R' ∧ R'.card < R.card) := by
  obtain ⟨T, hTR, hTsize, hin, hout⟩ := exists_empty_boundary_triangle M hR hRmin
  cases T with
  | inl v₀ =>
    rcases exists_case0_lens_drop_vert M h12 hR hTR hTsize hin hout with
      ⟨D', instD', M', hlt, hs⟩ | ⟨M', R', hs, hR', hlt⟩
    · exact Or.inl ⟨D', instD', M', hlt, Or.inl hs⟩
    · exact Or.inr ⟨M', R', Or.inl hs, hR', hlt⟩
  | inr f₀ =>
    let R_d : Finset (M.dual.Vert ⊕ M.dual.Face) := R.map (dualFaceSwap M).toEmbedding
    have hR_d : IsLens M.dual R_d := (isLens_dual_map M R).2.2.2.2.mpr hR
    have hcard_d : R_d.card = R.card := Finset.card_map _
    have hf₀_mem : Sum.inl f₀ ∈ R_d := by
      rw [← dualFaceSwap_inr M f₀]; exact Finset.mem_map_of_mem _ hTR
    have hf₀_deg : M.dual.degree f₀ = 3 := by
      have h1 := medialFaceSize_dualFaceSwap M (Sum.inr f₀)
      rw [dualFaceSwap_inr, hTsize] at h1
      exact h1
    have hdual_nbr : ∀ p : D × Bool, medialFaceOf M p = Sum.inr f₀ →
        let q' := medialFaceRot M.dual (dualDartSwap p)
        medialFaceOf M.dual q' = Sum.inl f₀ ∧
        (medialFaceOf M.dual (medialInv M.dual q') ∈ R_d ↔
          medialFaceOf M (medialInv M p) ∈ R) := fun p hp ↦ by
      dsimp only
      have h1 : medialFaceOf M.dual (medialFaceRot M.dual (dualDartSwap p)) = Sum.inl f₀ := by
        rw [medialFaceOf_faceRot, medialFaceOf_dual_dualDartSwap, hp, dualFaceSwap_inr]
      have hrot_swap : medialRot M.dual (dualDartSwap p) =
          dualDartSwap ((medialRot M ^ 3) p) := by
        have hstep := dualDartSwap_medialRot M ((medialRot M ^ 3) p)
        rw [medialRot_apply_cube] at hstep
        rw [hstep, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
      have h2 : medialFaceOf M.dual (medialInv M.dual (medialFaceRot M.dual (dualDartSwap p))) =
          dualFaceSwap M (medialFaceOf M (medialInv M p)) := by
        rw [medialFaceRot_eq, medialInv_apply_self, hrot_swap, medialFaceOf_dual_dualDartSwap,
          medialRot_pow_three, ← medialFaceOf_medialInv]
      refine ⟨h1, ?_⟩
      rw [h2]; simp [R_d]
    have hin_d : ∃ p : D × Bool, medialFaceOf M.dual p = Sum.inl f₀ ∧
        medialFaceOf M.dual (medialInv M.dual p) ∈ R_d := by
      rcases hin with ⟨p, hp, hpR⟩
      exact ⟨medialFaceRot M.dual (dualDartSwap p), (hdual_nbr p hp).1,
        (hdual_nbr p hp).2.mpr hpR⟩
    have hout_d : ∃ q : D × Bool, medialFaceOf M.dual q = Sum.inl f₀ ∧
        medialFaceOf M.dual (medialInv M.dual q) ∉ R_d := by
      rcases hout with ⟨q, hq, hqR⟩
      exact ⟨medialFaceRot M.dual (dualDartSwap q), (hdual_nbr q hq).1,
        mt (hdual_nbr q hq).2.mp hqR⟩
    rcases exists_case0_lens_drop_vert M.dual h12 hR_d hf₀_mem hf₀_deg hin_d hout_d with
      ⟨D', instD', M', hlt, hs⟩ | ⟨M', R', hs, hR', hlt⟩
    · exact Or.inl ⟨D', instD', M', hlt, Or.inr hs⟩
    · exact Or.inr ⟨M', R', Or.inr hs, hR', hcard_d ▸ hlt⟩

/-! ### 3. Lexicographic Induction and Steinitz Sufficiency -/

/-- Every combinatorial $3$-polyhedral map reduces to $K_4$ via polar duality and degree-$3$
vertex reductions. -/
theorem reducesToK4_of_polyhedralMap :
    ∀ {D : Type} [Fintype D] (M : PolyhedralMap D), ReducesToK4 M := by
  have hmain : ∀ n : ℕ, ∀ {D : Type} [Fintype D] (M : PolyhedralMap D),
      Fintype.card D = n → ReducesToK4 M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro D _ M hcard
      by_cases h12 : Fintype.card D ≤ 12
      · exact ReducesToK4.base M (natCard_vert_eq_four_of_card_le_twelve M h12)
      · have hinner : ∀ k : ℕ, ∀ {D₁ : Type} [Fintype D₁] (M₁ : PolyhedralMap D₁),
            Fintype.card D₁ = n →
            (∃ R : Finset (M₁.Vert ⊕ M₁.Face), IsLens M₁ R ∧ R.card = k) →
            ReducesToK4 M₁ := by
          intro k
          induction k using Nat.strong_induction_on with
          | ind k ihk =>
            intro D₁ _ M₁ hcard₁ ⟨R₀, hR₀, hk₀⟩
            classical
            have hex : ∃ m : ℕ, ∃ R : Finset (M₁.Vert ⊕ M₁.Face), IsLens M₁ R ∧ R.card = m :=
              ⟨k, R₀, hR₀, hk₀⟩
            obtain ⟨R, hR, hRcard⟩ := Nat.find_spec hex
            have hRle : R.card ≤ k := by rw [hRcard]; exact Nat.find_min' hex ⟨R₀, hR₀, hk₀⟩
            have hRmin : ∀ R' : Finset (M₁.Vert ⊕ M₁.Face), IsLens M₁ R' → R.card ≤ R'.card :=
              fun R' hR' ↦ by rw [hRcard]; exact Nat.find_min' hex ⟨R', hR', rfl⟩
            rcases exists_lens_area_drop_or_strict M₁ (by omega) hR hRmin with
              ⟨D', instD', M', hlt, hslice⟩ | ⟨M', R', hslice, hR', hlt⟩
            · have hred' : ReducesToK4 M' := ihn (Fintype.card D') (by omega) M' rfl
              rcases hslice with hs | hs
              · exact ReducesToK4.deg3 hs hred'
              · exact ReducesToK4.dual (ReducesToK4.deg3 hs hred')
            · have hred' : ReducesToK4 M' := ihk R'.card (by omega) M' hcard₁ ⟨R', hR', rfl⟩
              rcases hslice with hs | hs
              · exact ReducesToK4.deg3 hs hred'
              · exact ReducesToK4.dual (ReducesToK4.deg3 hs hred')
        obtain ⟨R, hR⟩ := exists_isLens M
        exact hinner R.card M hcard ⟨R, hR, rfl⟩
  intro D _ M
  exact hmain (Fintype.card D) M rfl

/-- **Steinitz's Polyhedral Realization Theorem (Sufficiency)**: every finite $3$-vertex-connected
topologically planar simple graph is polyhedrally realizable. -/
theorem isPolyhedralRealizable_of_isVertexConnected_three_and_isTopologicallyPlanar
    {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.IsVertexConnected 3) (hplan : G.IsTopologicallyPlanar) :
    G.IsPolyhedralRealizable := by
  obtain ⟨D, instD, M, ⟨φ⟩⟩ :=
    exists_polyhedralMap_of_isVertexConnected_three_and_isWagnerPlanar hconn
      hplan.isKuratowskiPlanar.isWagnerPlanar
  exact φ.isPolyhedralRealizable_iff.mpr
    (realizesMap_of_reducesToK4 (reducesToK4_of_polyhedralMap M)).isPolyhedralRealizable

end PolyhedralProof

end SimpleGraph
