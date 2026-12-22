module

public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import PaperLib.Geometry.Polygon.Regular.Basic
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Data.Set.Card

/-!
# Distinct Triangles, Planar Lattice Patches, and Open Extremal Conjectures

Metric congruence-class counting carrier for three-point subsets ("distinct triangles") of a point
set, monotonicity and similarity-invariance laws, finite and small-set cardinality bounds, planar
regular-polygon vertex-set characterizations, finite two-dimensional lattice patches, and two open
extremal conjectures in discrete Euclidean geometry.

## Main declarations

* `Set.PointTriple`, `Set.distinctTriangleSetoid`, `Set.distinctTriangleCount`,
  `Set.distinctTriangleNatCard`: three-point subset carrier, metric congruence setoid, and
  `ℕ∞` / `ℕ` counts of congruence classes of triangles.
* `Set.distinctTriangleCount_mono`, `Set.AreSimilar.distinctTriangleCount_eq`,
  `Set.AreCongruent.distinctTriangleCount_eq`, `Isometry.distinctTriangleCount_image`,
  `Set.distinctTriangleCount_image_smul`, `Set.distinctTriangleCount_image_vadd`,
  `Set.distinctTriangleCount_image_add`: monotonicity and similarity / rigid-motion invariance.
* `Set.distinctTriangleCount_eq_zero_iff`, `Set.distinctTriangleCount_pos_iff`,
  `Set.distinctTriangleCount_triple`, `Set.distinctTriangleNatCard_le_choose_three`,
  `Set.le_distinctTriangleCount_of_pairwise_not_areCongruent`,
  `Set.four_le_distinctTriangleCount_of_pairwise_not_areCongruent`: small-set characterizations,
  binomial upper bound, and pairwise non-congruence lower bounds.
* `EuclideanGeometry.IsRegularPolygonVertexSet`, `EuclideanGeometry.latticePatch`,
  `EuclideanGeometry.squareLatticePatch`, `EuclideanGeometry.FourDistinctTrianglesMaxConjecture`,
  `EuclideanGeometry.SquareLatticeMinDistinctTrianglesConjecture`: regular `n`-gon vertex sets,
  planar lattice patches, and canonical open extremal conjectures.

## References

* Eyvindur A. Palsson, Edward Yu, *On Optimal Point Sets Determining Distinct Triangles*,
  arXiv:2308.13107 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Set

section PointTriple
variable {E F : Type*}

/-- The subtype `{T : Set E // T ⊆ P ∧ T.ncard = 3}` of three-element subsets of `P`. -/
abbrev PointTriple (P : Set E) : Type _ := {T : Set E // T ⊆ P ∧ T.ncard = 3}

/-- Every `T : PointTriple P` is a subset of `P`. -/
theorem PointTriple.subset {P : Set E} (T : PointTriple P) : T.val ⊆ P := T.property.1

/-- Every `T : PointTriple P` has `ncard` equal to `3`. -/
theorem PointTriple.ncard_eq {P : Set E} (T : PointTriple P) : T.val.ncard = 3 := T.property.2

/-- Every `T : PointTriple P` is finite. -/
theorem PointTriple.finite {P : Set E} (T : PointTriple P) : T.val.Finite :=
  finite_of_ncard_ne_zero (by rw [T.property.2]; decide)

/-- Every `T : PointTriple P` has `encard` equal to `3`. -/
theorem PointTriple.encard_eq {P : Set E} (T : PointTriple P) : T.val.encard = 3 := by
  rw [← T.finite.cast_ncard_eq, T.property.2]; rfl

private lemma ncard_triple {a b c : E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({a, b, c} : Set E).ncard = 3 := by
  have ha : a ∉ ({b, c} : Set E) := by simp [hab, hca.symm]
  rw [ncard_insert_of_notMem ha ((finite_singleton c).insert b), ncard_pair hbc]

/-- Constructs a `PointTriple P` from three pairwise distinct elements of `P`. -/
def PointTriple.ofTriple {P : Set E} {a b c : E} (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : PointTriple P :=
  ⟨{a, b, c}, by rintro x (rfl | rfl | rfl) <;> assumption, ncard_triple hab hbc hca⟩

@[simp] theorem PointTriple.val_ofTriple {P : Set E} {a b c : E} (ha : a ∈ P) (hb : b ∈ P)
    (hc : c ∈ P) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (PointTriple.ofTriple ha hb hc hab hbc hca).val = {a, b, c} := by rfl

/-- If `P` is finite, then `PointTriple P` is finite. -/
theorem Finite.finite_pointTriple {P : Set E} (hP : P.Finite) : Finite (PointTriple P) := by
  have := hP.powerset.to_subtype
  exact Finite.of_injective (fun T : PointTriple P ↦ (⟨T.val, T.property.1⟩ : 𝒫 P))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : 𝒫 P → Set E) h)

private def mapSubSet {P : Set E} {Q : Set F} (e : P ≃ Q) (T : Set E) : Set F :=
  (fun x : P ↦ (e x : F)) '' (Subtype.val ⁻¹' T)

private lemma mapSubSet_subset {P : Set E} {Q : Set F} (e : P ≃ Q) (T : Set E) :
    mapSubSet e T ⊆ Q := by rintro _ ⟨x, -, rfl⟩; exact (e x).property

private def equivMapSubSet {P : Set E} {Q : Set F} (e : P ≃ Q) {T : Set E} (hT : T ⊆ P) :
    T ≃ mapSubSet e T where
  toFun x := ⟨(e ⟨x.val, hT x.property⟩ : F), ⟨⟨x.val, hT x.property⟩, x.property, rfl⟩⟩
  invFun y := ⟨(e.symm ⟨y.val, mapSubSet_subset e T y.property⟩ : E), by
    rcases y.property with ⟨x, hx, heq⟩
    rwa [show (⟨y.val, mapSubSet_subset e T y.property⟩ : Q) = e x from Subtype.ext heq.symm,
      e.symm_apply_apply]⟩
  left_inv x := by simp
  right_inv y := Subtype.ext (by
    change (e (e.symm ⟨y.val, mapSubSet_subset e T y.property⟩) : F) =
        y.val; rw [e.apply_symm_apply])

private lemma mapSubSet_symm_mapSubSet {P : Set E} {Q : Set F} (e : P ≃ Q) {T : Set E}
    (hT : T ⊆ P) : mapSubSet e.symm (mapSubSet e T) = T := by
  ext x; simp only [mapSubSet, mem_image, mem_preimage]
  refine ⟨?_, fun hx ↦ ⟨e ⟨x, hT hx⟩, ⟨⟨x, hT hx⟩, hx, rfl⟩, by simp⟩⟩
  rintro ⟨y, ⟨z, hz, hy⟩, rfl⟩; rwa [show y = e z from Subtype.ext hy.symm, e.symm_apply_apply]

private def pointTripleEquivOfEquiv {P : Set E} {Q : Set F} (e : P ≃ Q) :
    PointTriple P ≃ PointTriple Q where
  toFun T := ⟨mapSubSet e T.val, mapSubSet_subset e T.val, by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr
        (equivMapSubSet e T.property.1), Nat.card_coe_set_eq,
      T.property.2]⟩
  invFun T := ⟨mapSubSet e.symm T.val, mapSubSet_subset e.symm T.val, by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (equivMapSubSet e.symm T.property.1),
      Nat.card_coe_set_eq, T.property.2]⟩
  left_inv T := Subtype.ext (mapSubSet_symm_mapSubSet e T.property.1)
  right_inv T := Subtype.ext (by simpa using mapSubSet_symm_mapSubSet e.symm T.property.1)

end PointTriple

section DistinctTriangles
variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Congruence setoid on `PointTriple P` via `Set.AreCongruent`. -/
def distinctTriangleSetoid (P : Set E) : Setoid (PointTriple P) where
  r T₁ T₂ := T₁.val.AreCongruent T₂.val
  iseqv := ⟨fun T ↦ AreCongruent.refl T.val, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] theorem distinctTriangleSetoid_rel {P : Set E} (T₁ T₂ : PointTriple P) :
    (distinctTriangleSetoid P).r T₁ T₂ ↔ T₁.val.AreCongruent T₂.val := by rfl

/-- Extended-natural number (`ℕ∞`) of congruence classes of three-point subsets of `P`. -/
noncomputable def distinctTriangleCount (P : Set E) : ℕ∞ :=
  ENat.card (Quotient (distinctTriangleSetoid P))

theorem distinctTriangleCount_def (P : Set E) :
    P.distinctTriangleCount = ENat.card (Quotient (distinctTriangleSetoid P)) := by rfl

/-- Natural-number count of congruence classes of three-point subsets of `P` (equal to `0` if
infinitely many congruence classes occur). -/
noncomputable def distinctTriangleNatCard (P : Set E) : ℕ :=
  Nat.card (Quotient (distinctTriangleSetoid P))

theorem distinctTriangleNatCard_def (P : Set E) :
    P.distinctTriangleNatCard = Nat.card (Quotient (distinctTriangleSetoid P)) := by rfl

/-- If `P` is finite, then `Quotient (distinctTriangleSetoid P)` is finite. -/
theorem Finite.finite_quotient_distinctTriangleSetoid {P : Set E} (hP : P.Finite) :
    Finite (Quotient (distinctTriangleSetoid P)) := by
  have := hP.finite_pointTriple
  exact Finite.of_surjective (Quotient.mk'' (s₁ := distinctTriangleSetoid P))
    fun q ↦ Quotient.inductionOn q fun T ↦ ⟨T, rfl⟩

/-- For finite `P`, `P.distinctTriangleCount` coerces `P.distinctTriangleNatCard` into `ℕ∞`. -/
theorem distinctTriangleCount_eq_natCast_of_finite {P : Set E} (hP : P.Finite) :
    P.distinctTriangleCount = (P.distinctTriangleNatCard : ℕ∞) := by
  have := hP.finite_quotient_distinctTriangleSetoid
  exact ENat.card_eq_coe_natCard (Quotient (distinctTriangleSetoid P))

@[simp] theorem toNat_distinctTriangleCount (P : Set E) :
    P.distinctTriangleCount.toNat = P.distinctTriangleNatCard := by
  by_cases h : Finite (Quotient (distinctTriangleSetoid P))
  · rw [distinctTriangleCount_def, distinctTriangleNatCard_def, ENat.card_eq_coe_natCard,
      ENat.toNat_natCast]
  · have := not_finite_iff_infinite.mp h
    rw [distinctTriangleCount_def, distinctTriangleNatCard_def, ENat.card_eq_top_of_infinite,
      ENat.toNat_top, Nat.card_eq_zero_of_infinite]

/-- Subset monotonicity of `Set.distinctTriangleCount`. -/
theorem distinctTriangleCount_mono {P Q : Set E} (hPQ : P ⊆ Q) :
    P.distinctTriangleCount ≤ Q.distinctTriangleCount := by
  let f : Quotient (distinctTriangleSetoid P) → Quotient (distinctTriangleSetoid Q) :=
    Quotient.lift (fun T ↦ @Quotient.mk _ (distinctTriangleSetoid Q)
      ⟨T.val, T.property.1.trans hPQ, T.property.2⟩) fun _ _ h ↦ Quotient.sound h
  refine ENat.card_le_card_of_injective (f := f) fun x y hxy ↦ ?_
  induction x using Quotient.ind with | _ T₁ =>
  induction y using Quotient.ind with | _ T₂ =>
  exact Quotient.sound (@Quotient.exact _ (distinctTriangleSetoid Q) _ _ hxy)

/-- Subset monotonicity of `Set.distinctTriangleNatCard` inside a finite ambient set `Q`. -/
theorem distinctTriangleNatCard_mono {P Q : Set E} (hPQ : P ⊆ Q) (hQ : Q.Finite) :
    P.distinctTriangleNatCard ≤ Q.distinctTriangleNatCard := by
  have hle := distinctTriangleCount_mono hPQ
  rw [distinctTriangleCount_eq_natCast_of_finite (hQ.subset hPQ),
    distinctTriangleCount_eq_natCast_of_finite hQ] at hle
  exact Nat.cast_le.mp hle

private lemma areCongruent_pointTripleEquiv_of_similar {P : Set E} {Q : Set F} {e : P ≃ Q}
    (he : Similar (fun x : P ↦ (x : E)) (fun x : P ↦ (e x : F)))
    {T₁ T₂ : PointTriple P} (hc : T₁.val.AreCongruent T₂.val) :
    (pointTripleEquivOfEquiv e T₁).val.AreCongruent (pointTripleEquivOfEquiv e T₂).val := by
  obtain ⟨r, hr0, hdist⟩ := he; obtain ⟨g, hg⟩ := hc
  let φ₁ := equivMapSubSet e T₁.property.1; let φ₂ := equivMapSubSet e T₂.property.1
  refine ⟨φ₁.symm.trans (g.trans φ₂), fun u v ↦ ?_⟩
  refine (ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr hr0) ENNReal.coe_ne_top).mp ?_
  have hu : (⟨u.val, mapSubSet_subset e T₁.val u.property⟩ : Q) =
      e ⟨(φ₁.symm u).val, T₁.property.1 (φ₁.symm u).property⟩ :=
    Subtype.ext (congrArg Subtype.val (φ₁.apply_symm_apply u)).symm
  have hv : (⟨v.val, mapSubSet_subset e T₁.val v.property⟩ : Q) =
      e ⟨(φ₁.symm v).val, T₁.property.1 (φ₁.symm v).property⟩ :=
    Subtype.ext (congrArg Subtype.val (φ₁.apply_symm_apply v)).symm
  have h₁ : (r : ENNReal) * edist u.val v.val = edist (φ₁.symm u).val (φ₁.symm v).val := by
    simpa [← hu, ← hv] using
      (hdist ⟨(φ₁.symm u).val, T₁.property.1
          (φ₁.symm u).property⟩ ⟨(φ₁.symm v).val, T₁.property.1 (φ₁.symm v).property⟩).symm
  have h₂ : (r : ENNReal) * edist (φ₂ (g (φ₁.symm u))).val (φ₂ (g (φ₁.symm v))).val =
      edist (g (φ₁.symm u)).val (g (φ₁.symm v)).val := by
    simpa [φ₂, equivMapSubSet] using (hdist ⟨(g (φ₁.symm u)).val, T₂.property.1 (g
        (φ₁.symm u)).property⟩
      ⟨(g (φ₁.symm v)).val, T₂.property.1 (g (φ₁.symm v)).property⟩).symm
  exact h₁.trans ((hg (φ₁.symm u) (φ₁.symm v)).trans h₂.symm)

/-- Bijection between distinct-triangle quotients induced by a similarity `P.AreSimilar Q`. -/
noncomputable def AreSimilar.distinctTriangleQuotientEquiv {P : Set E} {Q : Set F}
    (h : P.AreSimilar Q) :
    Quotient (distinctTriangleSetoid P) ≃ Quotient (distinctTriangleSetoid Q) := by
  let e : P ≃ Q := Classical.choose h
  have he : Similar (fun x : P ↦ (x : E)) (fun x : P ↦ (e x : F)) := Classical.choose_spec h
  have he_symm : Similar (fun y : Q ↦ (y : F)) (fun y : Q ↦ (e.symm y : E)) := by
    obtain ⟨r, hr, hdist⟩ := he.symm
    exact ⟨r, hr, fun y₁ y₂ ↦ by simpa using hdist (e.symm y₁) (e.symm y₂)⟩
  refine Quotient.congr (pointTripleEquivOfEquiv e) fun T₁ T₂ ↦
    ⟨areCongruent_pointTripleEquiv_of_similar he, fun hc ↦ ?_⟩
  have hc' := areCongruent_pointTripleEquiv_of_similar he_symm hc
  rwa [show pointTripleEquivOfEquiv e.symm (pointTripleEquivOfEquiv e T₁) = T₁ from
    (pointTripleEquivOfEquiv e).left_inv T₁,
    show pointTripleEquivOfEquiv e.symm (pointTripleEquivOfEquiv e T₂) = T₂ from
    (pointTripleEquivOfEquiv e).left_inv T₂] at hc'

/-- Similar sets span the same extended-natural number of distinct triangles. -/
theorem AreSimilar.distinctTriangleCount_eq {P : Set E} {Q : Set F} (h : P.AreSimilar Q) :
    P.distinctTriangleCount = Q.distinctTriangleCount :=
  ENat.card_congr h.distinctTriangleQuotientEquiv

/-- Similar sets span the same natural-number count of distinct triangles. -/
theorem AreSimilar.distinctTriangleNatCard_eq {P : Set E} {Q : Set F} (h : P.AreSimilar Q) :
    P.distinctTriangleNatCard = Q.distinctTriangleNatCard :=
  Nat.card_congr h.distinctTriangleQuotientEquiv

/-- Congruent sets span the same extended-natural number of distinct triangles. -/
theorem AreCongruent.distinctTriangleCount_eq {P : Set E} {Q : Set F} (h : P.AreCongruent Q) :
    P.distinctTriangleCount = Q.distinctTriangleCount := h.similar.distinctTriangleCount_eq

/-- Congruent sets span the same natural-number count of distinct triangles. -/
theorem AreCongruent.distinctTriangleNatCard_eq {P : Set E} {Q : Set F} (h : P.AreCongruent Q) :
    P.distinctTriangleNatCard = Q.distinctTriangleNatCard := h.similar.distinctTriangleNatCard_eq

/-- A set `P` spans zero congruence classes of triangles if and only if `P.encard ≤ 2`. -/
theorem distinctTriangleCount_eq_zero_iff {P : Set E} :
    P.distinctTriangleCount = 0 ↔ P.encard ≤ 2 := by
  have hisEmpty : IsEmpty (Quotient (distinctTriangleSetoid P)) ↔ IsEmpty (PointTriple P) :=
    ⟨fun h ↦ ⟨fun T ↦ h.false (Quotient.mk'' T)⟩,
      fun h ↦ ⟨fun q ↦ Quotient.inductionOn q h.false⟩⟩
  rw [distinctTriangleCount_def, ENat.card_eq_zero_iff_empty, hisEmpty]
  refine ⟨fun hempty ↦ ?_, fun hle ↦ ⟨fun T ↦ ?_⟩⟩
  · by_contra! hgt
    obtain ⟨T, hTP, hTcard⟩ := exists_subset_encard_eq (Order.succ_le_of_lt hgt : 3 ≤ P.encard)
    have hTfin : T.Finite := encard_ne_top_iff.mp (by rw [hTcard]; decide)
    exact hempty.false ⟨T, hTP, Nat.cast_injective (by rwa [hTfin.cast_ncard_eq])⟩
  · have h3 : (3 : ℕ∞) ≤ P.encard := by rw [← T.encard_eq]; exact encard_le_encard T.property.1
    exact absurd (h3.trans hle) (by decide)

/-- A set `P` spans at least one congruence class of triangles if and only if `3 ≤ P.encard`. -/
theorem distinctTriangleCount_pos_iff {P : Set E} :
    0 < P.distinctTriangleCount ↔ 3 ≤ P.encard := by
  rw [pos_iff_ne_zero, ne_eq, distinctTriangleCount_eq_zero_iff, not_le]
  exact ⟨Order.succ_le_of_lt, fun h ↦ lt_of_lt_of_le (by decide : (2 : ℕ∞) < 3) h⟩

/-- Any three pairwise distinct points determine exactly one congruence class of triangles. -/
theorem distinctTriangleCount_triple {a b c : E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({a, b, c} : Set E).distinctTriangleCount = 1 := by
  set P : Set E := {a, b, c}
  have hPfin : P.Finite := ((finite_singleton c).insert b).insert a
  have hPcard : P.ncard = 3 := ncard_triple hab hbc hca
  have huniq : Unique (Quotient (distinctTriangleSetoid P)) :=
    { default := Quotient.mk'' ⟨P, Subset.rfl, hPcard⟩
      uniq := fun q ↦ Quotient.inductionOn q fun T ↦
        congrArg (Quotient.mk'' (s₁ := distinctTriangleSetoid P))
          (Subtype.ext (eq_of_subset_of_ncard_le T.property.1
              (by rw [hPcard, T.property.2]) hPfin)) }
  rw [distinctTriangleCount_def, ENat.card_eq_coe_natCard, Nat.card_unique, Nat.cast_one]

/-- Natural-number form of `Set.distinctTriangleCount_triple`. -/
theorem distinctTriangleNatCard_triple {a b c : E} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ({a, b, c} : Set E).distinctTriangleNatCard = 1 := by
  simpa using congrArg ENat.toNat (distinctTriangleCount_triple hab hbc hca)

/-- A finite set `P` spans at most `(P.ncard).choose 3` congruence classes of triangles. -/
theorem distinctTriangleNatCard_le_choose_three {P : Set E} (hP : P.Finite) :
    P.distinctTriangleNatCard ≤ P.ncard.choose 3 := by
  classical
  have := hP.finite_pointTriple; have := hP.finite_quotient_distinctTriangleSetoid
  have hquot : P.distinctTriangleNatCard ≤ Nat.card (PointTriple P) :=
    Nat.card_le_card_of_surjective (Quotient.mk'' (s₁ := distinctTriangleSetoid P))
      fun q ↦ Quotient.inductionOn q fun T ↦ ⟨T, rfl⟩
  let s : Finset E := hP.toFinset
  let ι : PointTriple P → {t : Finset E // t ∈ s.powersetCard 3} := fun T ↦
    ⟨T.finite.toFinset, Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ hP.mem_toFinset.mpr (T.property.1 (T.finite.mem_toFinset.mp hx)),
        by rw [← ncard_eq_toFinset_card T.val T.finite, T.property.2]⟩⟩
  have hι : Function.Injective ι := fun T₁ T₂ h ↦ by
    have hfin : T₁.finite.toFinset = T₂.finite.toFinset := congrArg Subtype.val h
    exact Subtype.ext <| Set.ext fun x ↦ by
      rw [← T₁.finite.mem_toFinset, hfin, T₂.finite.mem_toFinset]
  have hs : Nat.card {t : Finset E // t ∈ s.powersetCard 3} = P.ncard.choose 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
      ← ncard_eq_toFinset_card P hP]
  exact hquot.trans (hs ▸ Nat.card_le_card_of_injective ι hι)

/-- Pairwise non-congruent triples `f : Fin k → PointTriple P` witness
`k ≤ P.distinctTriangleCount`. -/
theorem le_distinctTriangleCount_of_pairwise_not_areCongruent {P : Set E} {k : ℕ}
    (f : Fin k → PointTriple P) (hf : Pairwise fun i j ↦ ¬ (f i).val.AreCongruent (f j).val) :
    (k : ℕ∞) ≤ P.distinctTriangleCount := by
  have hinj : Function.Injective
      (fun i : Fin k ↦ Quotient.mk'' (s₁ := distinctTriangleSetoid P) (f i)) :=
    fun i j hij ↦ by_contra fun hne ↦ hf hne (Quotient.exact hij)
  simpa [distinctTriangleCount_def] using ENat.card_le_card_of_injective hinj

/-- Natural-number form of `Set.le_distinctTriangleCount_of_pairwise_not_areCongruent`. -/
theorem le_distinctTriangleNatCard_of_pairwise_not_areCongruent {P : Set E} (hP : P.Finite)
    {k : ℕ} (f : Fin k → PointTriple P)
    (hf : Pairwise fun i j ↦ ¬ (f i).val.AreCongruent (f j).val) :
    k ≤ P.distinctTriangleNatCard := by
  have hle := le_distinctTriangleCount_of_pairwise_not_areCongruent f hf
  rw [distinctTriangleCount_eq_natCast_of_finite hP] at hle; exact Nat.cast_le.mp hle

/-- Four pairwise non-congruent triples in `P` witness `4 ≤ P.distinctTriangleCount`. -/
theorem four_le_distinctTriangleCount_of_pairwise_not_areCongruent {P : Set E}
    (T₁ T₂ T₃ T₄ : PointTriple P)
    (h₁₂ : ¬ T₁.val.AreCongruent T₂.val) (h₁₃ : ¬ T₁.val.AreCongruent T₃.val)
    (h₁₄ : ¬ T₁.val.AreCongruent T₄.val) (h₂₃ : ¬ T₂.val.AreCongruent T₃.val)
    (h₂₄ : ¬ T₂.val.AreCongruent T₄.val) (h₃₄ : ¬ T₃.val.AreCongruent T₄.val) :
    4 ≤ P.distinctTriangleCount := by
  let f : Fin 4 → PointTriple P := fun i ↦
    match i.val with | 0 => T₁ | 1 => T₂ | 2 => T₃ | _ => T₄
  refine le_distinctTriangleCount_of_pairwise_not_areCongruent f fun i j hij hc ↦ ?_
  fin_cases i <;> fin_cases j <;> dsimp [f] at hij hc <;> first
    | exact hij rfl | exact h₁₂ hc | exact h₁₃ hc | exact h₁₄ hc | exact h₂₃ hc | exact h₂₄ hc
    | exact h₃₄ hc | exact h₁₂ hc.symm | exact h₁₃ hc.symm | exact h₁₄ hc.symm | exact h₂₃ hc.symm
    | exact h₂₄ hc.symm | exact h₃₄ hc.symm

end DistinctTriangles
end Set

namespace Isometry

/-- Isometric images preserve `Set.distinctTriangleCount`. -/
theorem distinctTriangleCount_image {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : Isometry f) (P : Set E) :
    (f '' P).distinctTriangleCount = P.distinctTriangleCount :=
  (Set.AreCongruent.of_isometry hf hf.injective).symm.distinctTriangleCount_eq

/-- Isometric images preserve `Set.distinctTriangleNatCard`. -/
theorem distinctTriangleNatCard_image {E F : Type*} [MetricSpace E] [PseudoMetricSpace F]
    {f : E → F} (hf : Isometry f) (P : Set E) :
    (f '' P).distinctTriangleNatCard = P.distinctTriangleNatCard :=
  (Set.AreCongruent.of_isometry hf hf.injective).symm.distinctTriangleNatCard_eq

end Isometry

namespace Set

/-- Translation by `v +ᵥ ·` preserves `Set.distinctTriangleCount`. -/
theorem distinctTriangleCount_image_vadd {E : Type*} [NormedAddCommGroup E] (v : E) (P : Set E) :
    ((v +ᵥ ·) '' P).distinctTriangleCount = P.distinctTriangleCount :=
  (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]).distinctTriangleCount_image P

/-- Translation by `v +ᵥ ·` preserves `Set.distinctTriangleNatCard`. -/
theorem distinctTriangleNatCard_image_vadd {E : Type*} [NormedAddCommGroup E] (v : E)
    (P : Set E) : ((v +ᵥ ·) '' P).distinctTriangleNatCard = P.distinctTriangleNatCard :=
  (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]).distinctTriangleNatCard_image P

/-- Translation by `· + v` preserves `Set.distinctTriangleCount`. -/
theorem distinctTriangleCount_image_add {E : Type*} [NormedAddCommGroup E] (P : Set E) (v : E) :
    ((· + v) '' P).distinctTriangleCount = P.distinctTriangleCount :=
  (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]).distinctTriangleCount_image P

/-- Translation by `· + v` preserves `Set.distinctTriangleNatCard`. -/
theorem distinctTriangleNatCard_image_add {E : Type*} [NormedAddCommGroup E] (P : Set E) (v : E) :
    ((· + v) '' P).distinctTriangleNatCard = P.distinctTriangleNatCard :=
  (Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]).distinctTriangleNatCard_image P

/-- Nonzero scalar dilation preserves `Set.distinctTriangleCount`. -/
theorem distinctTriangleCount_image_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {r : ℝ} (hr : r ≠ 0) :
    ((r • ·) '' P).distinctTriangleCount = P.distinctTriangleCount :=
  (AreSimilar.of_smul P hr).symm.distinctTriangleCount_eq

/-- Nonzero scalar dilation preserves `Set.distinctTriangleNatCard`. -/
theorem distinctTriangleNatCard_image_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {r : ℝ} (hr : r ≠ 0) :
    ((r • ·) '' P).distinctTriangleNatCard = P.distinctTriangleNatCard :=
  (AreSimilar.of_smul P hr).symm.distinctTriangleNatCard_eq

end Set

namespace EuclideanGeometry

/-- `P ⊆ ℝ²` is the vertex set of a non-degenerate regular `n`-gon if realized by some
`poly : Polygon (EuclideanSpace ℝ (Fin 2)) n` with non-degenerate edges that is regular with
respect to `stdPlaneOrientation`. -/
def IsRegularPolygonVertexSet (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
    poly.HasNondegenerateEdges ∧ poly.IsRegular stdPlaneOrientation ∧ poly.vertexSet = P

theorem isRegularPolygonVertexSet_def (n : ℕ) (P : Set (EuclideanSpace ℝ (Fin 2))) :
    IsRegularPolygonVertexSet n P ↔
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        poly.HasNondegenerateEdges ∧ poly.IsRegular stdPlaneOrientation ∧ poly.vertexSet = P := by
  rfl

@[simp] theorem isRegularPolygonVertexSet_iff {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsRegularPolygonVertexSet n P ↔
      ∃ poly : Polygon (EuclideanSpace ℝ (Fin 2)) n,
        poly.HasNondegenerateEdges ∧ poly.IsRegular stdPlaneOrientation ∧ poly.vertexSet = P := by
  rfl

/-- For `3 ≤ n`, `IsRegularPolygonVertexSet n P` holds iff `P` is the vertex set of
`Polygon.regular n c r θ₀` for some `c`, `0 < r`, and `θ₀`. -/
theorem isRegularPolygonVertexSet_iff_exists_regular {n : ℕ} (hn : 3 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin 2))} :
    IsRegularPolygonVertexSet n P ↔
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r θ₀ : ℝ),
        0 < r ∧ (Polygon.regular n c r θ₀).vertexSet = P := by
  rw [isRegularPolygonVertexSet_def]; refine ⟨?_, ?_⟩
  · rintro ⟨poly, hne, hreg, rfl⟩
    let i0 : Fin n := ⟨0, by omega⟩
    have hpos_i0 := (Polygon.hasNondegenerateEdges_iff_edgeLength_pos poly).mp hne i0
    rcases Polygon.isRegular_iff_exists_regular.mp hreg with
      ⟨c, r, θ₀, hr, hpoly⟩ | ⟨c, r, θ₀, hr, hrev⟩
    · refine ⟨c, r, θ₀, lt_of_le_of_ne hr ?_, congrArg Polygon.vertexSet hpoly.symm⟩
      rintro rfl; rw [hpoly, Polygon.edgeLength_regular (by omega) c le_rfl θ₀ i0] at hpos_i0
      linarith
    · refine ⟨c, r, θ₀, lt_of_le_of_ne hr ?_,
        (congrArg Polygon.vertexSet hrev.symm).trans poly.vertexSet_reverse⟩
      rintro rfl
      have hpos_rev : 0 < poly.reverse.edgeLength i0 := by
        rw [Polygon.edgeLength_reverse]
        exact (Polygon.hasNondegenerateEdges_iff_edgeLength_pos poly).mp hne _
      rw [hrev, Polygon.edgeLength_regular (by omega) c le_rfl θ₀ i0] at hpos_rev; linarith
  · rintro ⟨c, r, θ₀, hr, rfl⟩
    have : NeZero n := ⟨by omega⟩
    have hconv := Polygon.isStrictlyPosConvex_regular hn c hr θ₀
    exact ⟨Polygon.regular n c r θ₀, hconv.hasNondegenerateVertices.hasNondegenerateEdges,
      Polygon.isRegular_regular n c hr.le θ₀, rfl⟩

/-- Every non-degenerate regular `n`-gon (`3 ≤ n`, `0 < r`) has `n` distinct vertices. -/
theorem ncard_vertexSet_regular {n : ℕ} (hn : 3 ≤ n) (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) : (Polygon.regular n c r θ₀).vertexSet.ncard = n := by
  rw [Polygon.vertexSet_def,
    Set.ncard_range_of_injective (Polygon.isStrictlyPosConvex_regular hn c hr θ₀).injective,
    Nat.card_fin]

/-- The vertex set of `Polygon.regular 3 c r θ₀` (`0 < r`) spans exactly one triangle class. -/
theorem distinctTriangleCount_vertexSet_regular_three (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    (Polygon.regular 3 c r θ₀).vertexSet.distinctTriangleCount = 1 := by
  set p := Polygon.regular 3 c r θ₀
  have hinj := (Polygon.isStrictlyPosConvex_regular (n := 3) (by decide) c hr θ₀).injective
  have hv : p.vertexSet = {p 0, p 1, p 2} := by
    ext x; simp only [Polygon.mem_vertexSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
      by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
  rw [hv]
  exact Set.distinctTriangleCount_triple (hinj.ne (by decide)) (hinj.ne (by decide))
    (hinj.ne (by decide))

/-- Natural-number form of `EuclideanGeometry.distinctTriangleCount_vertexSet_regular_three`. -/
theorem distinctTriangleNatCard_vertexSet_regular_three (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ}
    (hr : 0 < r) (θ₀ : ℝ) :
    (Polygon.regular 3 c r θ₀).vertexSet.distinctTriangleNatCard = 1 := by
  simpa using congrArg ENat.toNat (distinctTriangleCount_vertexSet_regular_three c hr θ₀)

/-- Finite planar lattice patch `{u a + v b | u, v ∈ ℤ, 0 ≤ u < √n, 0 ≤ v < √n}` in `ℝ²`. -/
def latticePatch (a b : EuclideanSpace ℝ (Fin 2)) (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ u v : ℤ, 0 ≤ u ∧ (u : ℝ) < Real.sqrt n ∧
    0 ≤ v ∧ (v : ℝ) < Real.sqrt n ∧ x = (u : ℝ) • a + (v : ℝ) • b}

theorem latticePatch_def (a b : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    latticePatch a b n = {x | ∃ u v : ℤ, 0 ≤ u ∧ (u : ℝ) < Real.sqrt n ∧
      0 ≤ v ∧ (v : ℝ) < Real.sqrt n ∧ x = (u : ℝ) • a + (v : ℝ) • b} := by rfl

@[simp] theorem mem_latticePatch_iff {a b : EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ latticePatch a b n ↔ ∃ u v : ℤ, 0 ≤ u ∧ (u : ℝ) < Real.sqrt n ∧
      0 ≤ v ∧ (v : ℝ) < Real.sqrt n ∧ x = (u : ℝ) • a + (v : ℝ) • b := by rfl

/-- Every planar lattice patch `latticePatch a b n` is finite. -/
theorem finite_latticePatch (a b : EuclideanSpace ℝ (Fin 2)) (n : ℕ) :
    (latticePatch a b n).Finite := by
  have hsqrt : Real.sqrt n ≤ (n : ℝ) + 1 := by
    have hsq : (Real.sqrt n) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    nlinarith [Real.sqrt_nonneg n, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hbox := (Set.finite_Icc 0 (n : ℤ)).prod (Set.finite_Icc 0 (n : ℤ))
  refine (hbox.image fun p : ℤ × ℤ ↦ (p.1 : ℝ) • a + (p.2 : ℝ) • b).subset ?_
  rintro x ⟨u, v, hu0, hu, hv0, hv, rfl⟩
  have hun : u < n + 1 := Int.cast_lt.mp (by push_cast; exact lt_of_lt_of_le hu hsqrt)
  have hvn : v < n + 1 := Int.cast_lt.mp (by push_cast; exact lt_of_lt_of_le hv hsqrt)
  exact ⟨(u, v), ⟨⟨hu0, by omega⟩, ⟨hv0, by omega⟩⟩, rfl⟩

/-- Under `LinearIndependent ℝ ![a, b]`, `latticePatch a b (m ^ 2)` has cardinality `m ^ 2`. -/
theorem ncard_latticePatch_sq {a b : EuclideanSpace ℝ (Fin 2)}
    (hab : LinearIndependent ℝ ![a, b]) (m : ℕ) :
    (latticePatch a b (m ^ 2)).ncard = m ^ 2 := by
  let φ : Fin m × Fin m → EuclideanSpace ℝ (Fin 2) := fun p ↦ (p.1.val : ℝ) • a + (p.2.val : ℝ) • b
  have hφ_inj : Function.Injective φ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    have hlin := Fintype.linearIndependent_iff.mp hab ![(i₁.val : ℝ) - i₂.val, (j₁.val : ℝ) -
        j₂.val] (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_smul]
      simpa only [φ, add_sub_add_comm] using sub_eq_zero.mpr heq)
    exact Prod.ext (Fin.ext (Nat.cast_injective (sub_eq_zero.mp (by simpa using hlin 0))))
      (Fin.ext (Nat.cast_injective (sub_eq_zero.mp (by simpa using hlin 1))))
  have hrange : latticePatch a b (m ^ 2) = Set.range φ := by
    ext x; rw [mem_latticePatch_iff, Set.mem_range]
    rw [show Real.sqrt ((m ^ 2 : ℕ) : ℝ) = m by push_cast; exact Real.sqrt_sq (Nat.cast_nonneg m)]
    refine ⟨?_, fun ⟨⟨i, j⟩, h⟩ ↦ ⟨i.val, j.val, Nat.cast_nonneg i.val, by exact_mod_cast i.isLt,
      Nat.cast_nonneg j.val, by exact_mod_cast j.isLt, by simpa [φ] using h.symm⟩⟩
    rintro ⟨u, v, hu0, hum, hv0, hvm, rfl⟩
    have hum' : u < (m : ℤ) := by exact_mod_cast hum
    have hvm' : v < (m : ℤ) := by exact_mod_cast hvm
    refine ⟨(⟨u.toNat, by omega⟩, ⟨v.toNat, by omega⟩), ?_⟩
    have hu_eq : ((u.toNat : ℕ) : ℝ) = (u : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hu0
    have hv_eq : ((v.toNat : ℕ) : ℝ) = (v : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hv0
    simp [φ, hu_eq, hv_eq]
  rw [hrange, Set.ncard_range_of_injective hφ_inj, Nat.card_prod, Nat.card_fin, sq]

/-- Standard `n`-point square lattice patch `[0, √n)² ∩ ℤ²` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def squareLatticePatch (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  latticePatch (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) n

theorem squareLatticePatch_def (n : ℕ) :
    squareLatticePatch n =
      latticePatch (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) n := by rfl

@[simp] theorem mem_squareLatticePatch_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareLatticePatch n ↔ ∃ u v : ℤ, 0 ≤ u ∧ (u : ℝ) < Real.sqrt n ∧
      0 ≤ v ∧ (v : ℝ) < Real.sqrt n ∧
      x = (u : ℝ) • EuclideanSpace.single 0 (1 : ℝ) +
        (v : ℝ) • EuclideanSpace.single 1 (1 : ℝ) := by rfl

/-- Every standard square lattice patch `squareLatticePatch n` is finite. -/
theorem finite_squareLatticePatch (n : ℕ) : (squareLatticePatch n).Finite :=
  finite_latticePatch _ _ n

private lemma linearIndependent_single_zero_one :
    LinearIndependent ℝ ![EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ)] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i
  have hcoord := congrFun (congrArg WithLp.ofLp hg) i
  fin_cases i <;>
    simpa [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply] using hcoord

/-- The square lattice patch `squareLatticePatch (m ^ 2)` has cardinality `m ^ 2`. -/
@[simp] theorem ncard_squareLatticePatch_sq (m : ℕ) :
    (squareLatticePatch (m ^ 2)).ncard = m ^ 2 :=
  ncard_latticePatch_sq linearIndependent_single_zero_one m

/-- Open conjecture (Palsson and Yu, *Electron. J. Combin.* 31(2) (2024), Paper No. P2.17):
every subset of the Euclidean plane determining at most four congruence classes of triangles has
cardinality at most `7`, and equality holds if and only if the set is the vertex set of a
non-degenerate regular heptagon. -/
def FourDistinctTrianglesMaxConjecture : Prop :=
  (∀ P : Set (EuclideanSpace ℝ (Fin 2)), P.distinctTriangleCount ≤ 4 → P.encard ≤ 7) ∧
    ∀ P : Set (EuclideanSpace ℝ (Fin 2)),
      P.distinctTriangleCount ≤ 4 ∧ P.encard = 7 ↔ IsRegularPolygonVertexSet 7 P

theorem fourDistinctTrianglesMaxConjecture_def :
    FourDistinctTrianglesMaxConjecture ↔
      (∀ P : Set (EuclideanSpace ℝ (Fin 2)), P.distinctTriangleCount ≤ 4 → P.encard ≤ 7) ∧
        ∀ P : Set (EuclideanSpace ℝ (Fin 2)),
          P.distinctTriangleCount ≤ 4 ∧ P.encard = 7 ↔ IsRegularPolygonVertexSet 7 P := by rfl

@[simp] theorem fourDistinctTrianglesMaxConjecture_iff :
    FourDistinctTrianglesMaxConjecture ↔
      (∀ P : Set (EuclideanSpace ℝ (Fin 2)), P.distinctTriangleCount ≤ 4 → P.encard ≤ 7) ∧
        ∀ P : Set (EuclideanSpace ℝ (Fin 2)),
          P.distinctTriangleCount ≤ 4 ∧ P.encard = 7 ↔ IsRegularPolygonVertexSet 7 P := by rfl

/-- Under `FourDistinctTrianglesMaxConjecture`, every planar set determining at most four
congruence classes of triangles is finite of cardinality at most `7`. -/
theorem FourDistinctTrianglesMaxConjecture.finite_and_ncard_le_seven
    (h : FourDistinctTrianglesMaxConjecture) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : P.distinctTriangleCount ≤ 4) : P.Finite ∧ P.ncard ≤ 7 := by
  have henc := h.1 P hP
  have hfin : P.Finite := Set.encard_ne_top_iff.mp (ne_of_lt (lt_of_le_of_lt henc (by decide)))
  exact ⟨hfin, Nat.cast_le.mp (by rwa [← hfin.cast_ncard_eq] at henc)⟩

/-- Under `FourDistinctTrianglesMaxConjecture`, every planar set of extended cardinality at least
`8` determines at least `5` congruence classes of triangles. -/
theorem FourDistinctTrianglesMaxConjecture.five_le_of_eight_le_encard
    (h : FourDistinctTrianglesMaxConjecture) {P : Set (EuclideanSpace ℝ (Fin 2))}
    (hP : 8 ≤ P.encard) : 5 ≤ P.distinctTriangleCount := by
  by_contra! hlt
  have hle4 : P.distinctTriangleCount ≤ 4 :=
    match P.distinctTriangleCount, hlt with
    | ⊤, hlt => absurd hlt (by simp)
    | (k : ℕ), hlt => Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt))
  exact absurd (hP.trans (h.1 P hle4)) (by decide)

open Asymptotics Filter in
/-- Open conjecture (Palsson and Yu, *Electron. J. Combin.* 31(2) (2024), Paper No. P2.17):
there exists `c₀ ∈ ℝ` such that the `n`-point square lattice patch spans `c₀ n² + o(n²)` distinct
triangles, and for every pair of `ℝ`-linearly independent vectors `a, b ∈ ℝ²`, the `n`-point
lattice patch generated by `a` and `b` spans at least `c₀ n² + o(n²)` distinct triangles. -/
def SquareLatticeMinDistinctTrianglesConjecture : Prop :=
  ∃ c₀ : ℝ,
    ((fun n : ℕ ↦ ((squareLatticePatch n).distinctTriangleNatCard : ℝ) - c₀ * (n : ℝ) ^ 2)
      =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
    ∀ a b : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![a, b] →
      ∃ g : ℕ → ℝ, (g =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
        ∀ n : ℕ, c₀ * (n : ℝ) ^ 2 + g n ≤ ((latticePatch a b n).distinctTriangleNatCard : ℝ)

open Asymptotics Filter in
theorem squareLatticeMinDistinctTrianglesConjecture_def :
    SquareLatticeMinDistinctTrianglesConjecture ↔
      ∃ c₀ : ℝ,
        ((fun n : ℕ ↦ ((squareLatticePatch n).distinctTriangleNatCard : ℝ) - c₀ * (n : ℝ) ^ 2)
          =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
        ∀ a b : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![a, b] →
          ∃ g : ℕ → ℝ, (g =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
            ∀ n : ℕ,
              c₀ * (n : ℝ) ^ 2 + g n ≤ ((latticePatch a b n).distinctTriangleNatCard : ℝ) := by
  rfl

open Asymptotics Filter in
@[simp] theorem squareLatticeMinDistinctTrianglesConjecture_iff :
    SquareLatticeMinDistinctTrianglesConjecture ↔
      ∃ c₀ : ℝ,
        ((fun n : ℕ ↦ ((squareLatticePatch n).distinctTriangleNatCard : ℝ) - c₀ * (n : ℝ) ^ 2)
          =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
        ∀ a b : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![a, b] →
          ∃ g : ℕ → ℝ, (g =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
            ∀ n : ℕ,
              c₀ * (n : ℝ) ^ 2 + g n ≤ ((latticePatch a b n).distinctTriangleNatCard : ℝ) := by
  rfl

open Asymptotics Filter in
/-- Under `SquareLatticeMinDistinctTrianglesConjecture`, there exists `c₀ ≥ 0` giving the
square-lattice asymptotic and `(c₀ - ε) n² ≤ (latticePatch a b n).distinctTriangleNatCard`
eventually for every linearly independent pair `a, b` and every `ε > 0`. -/
theorem SquareLatticeMinDistinctTrianglesConjecture.eventually_le
    (h : SquareLatticeMinDistinctTrianglesConjecture) :
    ∃ c₀ : ℝ, 0 ≤ c₀ ∧
      ((fun n : ℕ ↦ ((squareLatticePatch n).distinctTriangleNatCard : ℝ) - c₀ * (n : ℝ) ^ 2)
        =o[atTop] fun n : ℕ ↦ (n : ℝ) ^ 2) ∧
      ∀ a b : EuclideanSpace ℝ (Fin 2), LinearIndependent ℝ ![a, b] →
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
          (c₀ - ε) * (n : ℝ) ^ 2 ≤ ((latticePatch a b n).distinctTriangleNatCard : ℝ) := by
  obtain ⟨c₀, hsq, hmin⟩ := h
  have hc₀ : 0 ≤ c₀ := by
    by_contra! hneg
    obtain ⟨n, hn_bd, hn1⟩ := ((hsq.bound (by linarith : 0 < -c₀ / 2)).and
      (eventually_ge_atTop 1)).exists
    have hn2_pos : 0 < (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hn2_pos] at hn_bd
    nlinarith [(abs_le.mp hn_bd).2,
      (Nat.cast_nonneg _ : (0 : ℝ) ≤ (squareLatticePatch n).distinctTriangleNatCard)]
  refine ⟨c₀, hc₀, hsq, fun a b hab ε hε ↦ ?_⟩
  obtain ⟨g, hg, hgle⟩ := hmin a b hab
  refine (hg.bound hε).mono fun n hn ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))] at hn
  linarith [(abs_le.mp hn).1, hgle n]

open Asymptotics Filter in
/-- Under `SquareLatticeMinDistinctTrianglesConjecture`, for any linearly independent `a, b ∈ ℝ²`
and `ε > 0`, `(squareLatticePatch n).distinctTriangleNatCard - ε n²` is eventually bounded above
by `(latticePatch a b n).distinctTriangleNatCard`. -/
theorem SquareLatticeMinDistinctTrianglesConjecture.eventually_sub_le
    (h : SquareLatticeMinDistinctTrianglesConjecture)
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : LinearIndependent ℝ ![a, b]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((squareLatticePatch n).distinctTriangleNatCard : ℝ) - ε * (n : ℝ) ^ 2 ≤
        ((latticePatch a b n).distinctTriangleNatCard : ℝ) := by
  obtain ⟨c₀, -, hsq, hmin⟩ := h.eventually_le
  have hε2 : 0 < ε / 2 := half_pos hε
  refine ((hsq.bound hε2).and (hmin a b hab (ε / 2) hε2)).mono fun n ⟨h₁, h₂⟩ ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ))] at h₁
  linarith [(abs_le.mp h₁).2]

end EuclideanGeometry
