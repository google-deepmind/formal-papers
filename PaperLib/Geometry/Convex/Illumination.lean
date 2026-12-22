module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Point-Source Illumination, Covering Numbers, and the Boltyanski--Martini--Soltan Equivalence

Point-source illumination and translation covering numbers for convex bodies in real topological
vector spaces and normed spaces: invariance, line-intersection criteria, qualitative and
quantitative homothety-to-illumination bridges, the four-way Boltyanski--Martini--Soltan
equivalence (`List.TFAE`), the Hadwiger--Gohberg--Markus illumination conjecture ((Lean with
standard axioms) `Prop`,
never a `megatheorem`) with base cases $n = 0, 1$, and exact illumination number $2^n$ for cubes
and affine parallelotopes (`[NeZero n]`) alongside a `Fin 0 → ℝ` sharpness witness.

## Main declarations

- `Convex.IsPointIlluminatedBy`, `Convex.PointIlluminates`, `Convex.ExteriorPointIlluminates`,
  `Convex.pointIlluminationNumber`, `Convex.natPointIlluminationNumber`, `Convex.coveringNumberBy`
- `Convex.isPointIlluminatedBy_iff_line_inter_interior`,
  `Convex.exteriorPointIlluminates_iff_line_inter_interior`
- `Convex.exists_radius_exteriorPointIlluminates_of_subset_iUnion_vadd_interior`,
  `Convex.smul_not_mem_of_mem_frontier_of_subset_vadd_smul`,
  `Convex.pointIlluminates_range_smul_of_subset_iUnion`,
  `Convex.exteriorPointIlluminates_range_smul_diff_of_subset_iUnion`,
  `Convex.exteriorPointIlluminates_range_smul_of_subset_iUnion`
- `Convex.boltyanski_martini_soltan_tfae`,
  `Convex.pointIlluminationNumber_eq_coveringNumber_interior`,
  `Convex.pointIlluminationNumber_lt_top`
- `Convex.HadwigerIlluminationConjecture`,
  `Convex.hadwigerIlluminationConjecture_iff_smaller_homothetic_cover`,
  `Convex.hadwigerIlluminationConjecture_one`
- `Convex.coveringNumberBy_closedBall_pi_interior`, `Convex.pointIlluminationNumber_closedBall_pi`,
  `Convex.pointIlluminationNumber_image_affineEquiv_closedBall_pi`
-/

@[expose] public section

open Set Metric
open scoped Pointwise Topology

namespace Convex

/-! ### Private helpers -/

private lemma add_smul_sub_eq_homothety {E : Type*} [AddCommGroup E] [Module ℝ E]
    (w x : E) {R : ℝ} (hR : 1 < R) :
    w + (1 / (R - 1)) • (w - R • x) = (1 + 1 / (R - 1)) • (w - x) := by
  have h : (1 : ℝ) + 1 / (R - 1) = (1 / (R - 1)) * R := by
    field_simp [sub_ne_zero.mpr hR.ne']; ring
  rw [smul_sub, smul_smul, ← h]; module

private lemma iInf_card_le_coe_iff {α : Type*} (P : Finset α → Prop) (n : ℕ) :
    (⨅ (s : Finset α) (_ : P s), (s.card : ℕ∞)) ≤ (n : ℕ∞) ↔
      ∃ s : Finset α, s.card ≤ n ∧ P s := by
  refine ⟨fun hn ↦ ?_, fun ⟨s, hc, hs⟩ ↦ (iInf₂_le s hs).trans (by exact_mod_cast hc)⟩
  by_contra h; push Not at h
  have hge : ((n + 1 : ℕ) : ℕ∞) ≤ ⨅ (s : Finset α) (_ : P s), (s.card : ℕ∞) :=
    le_iInf₂ fun s hs ↦ by exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge fun hle ↦ h s hle hs)
  exact not_lt.mpr (hge.trans hn) (by exact_mod_cast Nat.lt_succ_self n)

private lemma iInf_card_lt_top_iff {α : Type*} (P : Finset α → Prop) :
    (⨅ (s : Finset α) (_ : P s), (s.card : ℕ∞)) < ⊤ ↔ ∃ s : Finset α, P s :=
  ⟨fun h ↦ let ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp h.ne
    let ⟨s, _, hs⟩ := (iInf_card_le_coe_iff P n).mp (by rw [← hn]); ⟨s, hs⟩,
   fun ⟨s, hs⟩ ↦ lt_of_le_of_lt (iInf₂_le s hs) (ENat.natCast_lt_top s.card)⟩

private lemma enat_eq_of_forall_le_coe_iff {a b : ℕ∞}
    (h : ∀ m : ℕ, a ≤ (m : ℕ∞) ↔ b ≤ (m : ℕ∞)) : a = b := by
  cases a with
  | top => cases b with | top => rfl | coe n => exact absurd ((h n).mpr le_rfl) (by simp)
  | coe n => cases b with
    | top => exact absurd ((h n).mp le_rfl) (by simp)
    | coe k => exact le_antisymm ((h k).mpr le_rfl) ((h n).mp le_rfl)

private lemma frontier_nonempty_of_isCompact_nonempty {E : Type*} [Nontrivial E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) : (frontier K).Nonempty := by
  by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h
  have hsub : K ⊆ interior K :=
    Set.sdiff_eq_empty.mp (by rwa [frontier, hK_comp.isClosed.closure_eq] at h)
  rcases isClopen_iff.mp
      ⟨hK_comp.isClosed, interior_eq_iff_isOpen.mp (interior_subset.antisymm hsub)⟩ with rfl | rfl
  · exact hK_ne.ne_empty rfl
  · obtain ⟨C, hC⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hnn : 0 ≤ (max C 0 + 1) / ‖v‖ := by positivity
    have hw : ‖((max C 0 + 1) / ‖v‖) • v‖ ≤ C := by
      simpa [mem_closedBall_zero_iff] using hC (mem_univ _)
    rw [norm_smul, Real.norm_of_nonneg hnn, div_mul_cancel₀ _ (norm_pos_iff.mpr hv).ne'] at hw
    linarith [le_max_left C 0]

/-! ### 1. Point-source illumination predicates and covering numbers -/

section BasicDefs
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- `x` is **point-illuminated** in `K` by `p` if `∃ t > 0, x + t • (x - p) ∈ interior K`. -/
def IsPointIlluminatedBy (K : Set E) (x p : E) : Prop :=
  ∃ t : ℝ, 0 < t ∧ x + t • (x - p) ∈ interior K

theorem isPointIlluminatedBy_def (K : Set E) (x p : E) :
    IsPointIlluminatedBy K x p = ∃ t : ℝ, 0 < t ∧ x + t • (x - p) ∈ interior K := rfl

@[simp, grind =] theorem isPointIlluminatedBy_iff {K : Set E} {x p : E} :
    IsPointIlluminatedBy K x p ↔ ∃ t : ℝ, 0 < t ∧ x + t • (x - p) ∈ interior K := Iff.rfl

theorem IsPointIlluminatedBy.mono {K L : Set E} {x p : E} (hKL : K ⊆ L)
    (h : IsPointIlluminatedBy K x p) : IsPointIlluminatedBy L x p :=
  let ⟨t, ht, hm⟩ := h; ⟨t, ht, interior_mono hKL hm⟩

/-- A set `P` **point-illuminates** `K` if every `x ∈ frontier K` is illuminated by some `p ∈ P`. -/
def PointIlluminates (P K : Set E) : Prop :=
  ∀ x ∈ frontier K, ∃ p ∈ P, IsPointIlluminatedBy K x p

theorem pointIlluminates_def (P K : Set E) :
    PointIlluminates P K = ∀ x ∈ frontier K, ∃ p ∈ P, IsPointIlluminatedBy K x p := rfl

@[simp, grind =] theorem pointIlluminates_iff {P K : Set E} :
    PointIlluminates P K ↔ ∀ x ∈ frontier K, ∃ p ∈ P, IsPointIlluminatedBy K x p := Iff.rfl

theorem PointIlluminates.mono_left {P Q K : Set E} (hPQ : P ⊆ Q) (h : PointIlluminates P K) :
    PointIlluminates Q K := fun x hx ↦ let ⟨p, hp, hi⟩ := h x hx; ⟨p, hPQ hp, hi⟩

/-- A set `P` **exterior point-illuminates** `K` if `P ⊆ Kᶜ` and `P` point-illuminates `K`. -/
def ExteriorPointIlluminates (P K : Set E) : Prop := P ⊆ Kᶜ ∧ PointIlluminates P K

theorem exteriorPointIlluminates_def (P K : Set E) :
    ExteriorPointIlluminates P K = (P ⊆ Kᶜ ∧ PointIlluminates P K) := rfl

@[simp, grind =] theorem exteriorPointIlluminates_iff {P K : Set E} :
    ExteriorPointIlluminates P K ↔ P ⊆ Kᶜ ∧ PointIlluminates P K := Iff.rfl

theorem ExteriorPointIlluminates.mono_left {P Q K : Set E} (hPQ : P ⊆ Q) (hQ : Q ⊆ Kᶜ)
    (h : ExteriorPointIlluminates P K) : ExteriorPointIlluminates Q K := ⟨hQ, h.2.mono_left hPQ⟩

/-- The **point illumination number** of `K` in `ℕ∞`: minimum cardinality of a finite exterior set
`P ⊆ Kᶜ` illuminating `K` (or `⊤` if none exists). -/
noncomputable def pointIlluminationNumber (K : Set E) : ℕ∞ :=
  ⨅ (P : Finset E) (_ : ExteriorPointIlluminates (P : Set E) K), (P.card : ℕ∞)

theorem pointIlluminationNumber_def (K : Set E) : pointIlluminationNumber K =
    ⨅ (P : Finset E) (_ : ExteriorPointIlluminates (P : Set E) K), (P.card : ℕ∞) := rfl

theorem pointIlluminationNumber_le_card {K : Set E} {P : Finset E}
    (hP : ExteriorPointIlluminates (P : Set E) K) :
    pointIlluminationNumber K ≤ (P.card : ℕ∞) := iInf₂_le P hP

theorem pointIlluminationNumber_le_coe_iff {K : Set E} {n : ℕ} :
    pointIlluminationNumber K ≤ (n : ℕ∞) ↔
      ∃ P : Finset E, P.card ≤ n ∧ ExteriorPointIlluminates (P : Set E) K :=
  iInf_card_le_coe_iff (fun P : Finset E ↦ ExteriorPointIlluminates (P : Set E) K) n

theorem pointIlluminationNumber_lt_top_iff {K : Set E} :
    pointIlluminationNumber K < ⊤ ↔ ∃ P : Finset E, ExteriorPointIlluminates (P : Set E) K :=
  iInf_card_lt_top_iff (fun P : Finset E ↦ ExteriorPointIlluminates (P : Set E) K)

theorem pointIlluminationNumber_eq_zero_iff {K : Set E} :
    pointIlluminationNumber K = 0 ↔ frontier K = ∅ := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl,
    pointIlluminationNumber_le_coe_iff]
  refine ⟨fun ⟨P, hc, _, hP⟩ ↦ ?_, fun hfr ↦ ⟨∅, le_rfl, by simp, fun x hx ↦ by simp [hfr] at hx⟩⟩
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc), Finset.coe_empty] at hP
  exact eq_empty_of_forall_notMem fun x hx ↦ (hP x hx).elim fun _ hp ↦ hp.1

@[simp] theorem pointIlluminationNumber_empty : pointIlluminationNumber (∅ : Set E) = 0 :=
  pointIlluminationNumber_eq_zero_iff.mpr frontier_empty

@[simp] theorem pointIlluminationNumber_univ : pointIlluminationNumber (univ : Set E) = 0 :=
  pointIlluminationNumber_eq_zero_iff.mpr frontier_univ

/-- The `ℕ`-valued point illumination number `(pointIlluminationNumber K).toNat`. Guard callers
with `pointIlluminationNumber K ≠ ⊤` to avoid the `ENat.toNat ⊤ = 0` totalized value. -/
noncomputable def natPointIlluminationNumber (K : Set E) : ℕ := (pointIlluminationNumber K).toNat

theorem natPointIlluminationNumber_def (K : Set E) :
    natPointIlluminationNumber K = (pointIlluminationNumber K).toNat := rfl

theorem coe_natPointIlluminationNumber {K : Set E} (hfin : pointIlluminationNumber K ≠ ⊤) :
    (natPointIlluminationNumber K : ℕ∞) = pointIlluminationNumber K := ENat.natCast_toNat hfin

theorem natPointIlluminationNumber_le_iff {K : Set E} {n : ℕ}
    (hfin : pointIlluminationNumber K ≠ ⊤) :
    natPointIlluminationNumber K ≤ n ↔ pointIlluminationNumber K ≤ (n : ℕ∞) := by
  rw [← coe_natPointIlluminationNumber hfin]; exact_mod_cast Iff.rfl
end BasicDefs

section CoveringNumber
variable {E : Type*} [AddCommMonoid E]

/-- The **translation covering number** `coveringNumberBy K L` in `ℕ∞`: minimum cardinality of a
finite set `X : Finset E` such that `K ⊆ ⋃ x ∈ X, (x +ᵥ L)` (or `⊤` if none exists). -/
noncomputable def coveringNumberBy (K L : Set E) : ℕ∞ :=
  ⨅ (X : Finset E) (_ : K ⊆ ⋃ x ∈ X, (x +ᵥ L)), (X.card : ℕ∞)

theorem coveringNumberBy_def (K L : Set E) :
    coveringNumberBy K L = ⨅ (X : Finset E) (_ : K ⊆ ⋃ x ∈ X, (x +ᵥ L)), (X.card : ℕ∞) := rfl

theorem coveringNumberBy_le_card {K L : Set E} {X : Finset E}
    (hX : K ⊆ ⋃ x ∈ X, (x +ᵥ L)) : coveringNumberBy K L ≤ (X.card : ℕ∞) := iInf₂_le X hX

theorem coveringNumberBy_le_coe_iff {K L : Set E} {n : ℕ} :
    coveringNumberBy K L ≤ (n : ℕ∞) ↔ ∃ X : Finset E, X.card ≤ n ∧ K ⊆ ⋃ x ∈ X, (x +ᵥ L) :=
  iInf_card_le_coe_iff (fun X ↦ K ⊆ ⋃ x ∈ X, (x +ᵥ L)) n

theorem coveringNumberBy_lt_top_iff {K L : Set E} :
    coveringNumberBy K L < ⊤ ↔ ∃ X : Finset E, K ⊆ ⋃ x ∈ X, (x +ᵥ L) :=
  iInf_card_lt_top_iff (fun X ↦ K ⊆ ⋃ x ∈ X, (x +ᵥ L))

theorem coveringNumberBy_mono_left {K₁ K₂ L : Set E} (h : K₁ ⊆ K₂) :
    coveringNumberBy K₁ L ≤ coveringNumberBy K₂ L :=
  le_iInf₂ fun _ hX ↦ coveringNumberBy_le_card (h.trans hX)

theorem coveringNumberBy_anti_right {K L₁ L₂ : Set E} (h : L₁ ⊆ L₂) :
    coveringNumberBy K L₂ ≤ coveringNumberBy K L₁ :=
  le_iInf₂ fun _ hX ↦ coveringNumberBy_le_card <| hX.trans <|
    iUnion₂_mono fun _ _ _ ⟨y, hy, hyEq⟩ ↦ ⟨y, h hy, hyEq⟩

theorem coveringNumberBy_eq_zero_iff {K L : Set E} : coveringNumberBy K L = 0 ↔ K = ∅ := by
  rw [← nonpos_iff_eq_zero, show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, coveringNumberBy_le_coe_iff]
  refine ⟨fun ⟨X, hc, hX⟩ ↦ ?_, fun h ↦ ⟨∅, le_rfl, h ▸ empty_subset _⟩⟩
  rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hc)] at hX
  exact subset_empty_iff.mp (by simpa using hX)

@[simp] theorem coveringNumberBy_empty_left (L : Set E) : coveringNumberBy (∅ : Set E) L = 0 :=
  coveringNumberBy_eq_zero_iff.mpr rfl

theorem coveringNumberBy_self_of_nonempty {K : Set E} (hK : K.Nonempty) :
    coveringNumberBy K K = 1 := by
  refine le_antisymm ((coveringNumberBy_le_card (X := {0}) fun _ hx ↦
    mem_biUnion (Finset.mem_singleton_self 0) (by simpa using hx)).trans (by simp))
    (le_iInf₂ fun X hX ↦ ?_)
  have hne : X.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    obtain ⟨x, hx⟩ := hK; simpa [h] using hX hx
  exact_mod_cast Finset.one_le_card.mpr hne
end CoveringNumber

section Invariance

private lemma coveringNumberBy_image_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (K L : Set E) :
    coveringNumberBy (e '' K) (e '' L) ≤ coveringNumberBy K L :=
  le_iInf₂ fun X hX ↦ (coveringNumberBy_le_card
    (X := X.map e.linear.toEquiv.toEmbedding) <| by
      rintro _ ⟨a, ha, rfl⟩; obtain ⟨x, hxX, ⟨t, ht, hxt⟩⟩ := mem_iUnion₂.mp (hX ha)
      exact mem_iUnion₂.mpr ⟨e.linear x, Finset.mem_map_of_mem _ hxX, e t, ⟨t, ht, rfl⟩, by
        change e.linear x +ᵥ e t = e a; rw [← e.map_vadd t x]; exact congr_arg e hxt⟩).trans
    (by simp)

/-- `Convex.coveringNumberBy` is invariant under affine equivalences. -/
theorem coveringNumberBy_image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (e : E ≃ᵃ[ℝ] F) (K L : Set E) :
    coveringNumberBy (e '' K) (e '' L) = coveringNumberBy K L := by
  refine le_antisymm (coveringNumberBy_image_le e K L) ?_
  have hb := coveringNumberBy_image_le e.symm (e '' K) (e '' L)
  rwa [show e.symm '' (e '' K) = K by ext x; simp, show e.symm '' (e '' L) = L by ext x; simp] at hb

theorem coveringNumberBy_vadd_left {E : Type*} [AddCommGroup E] (v : E) (K L : Set E) :
    coveringNumberBy (v +ᵥ K) L = coveringNumberBy K L := by
  have hle : ∀ (w : E) (S : Set E), coveringNumberBy (w +ᵥ S) L ≤ coveringNumberBy S L :=
    fun w S ↦ le_iInf₂ fun X hX ↦ (coveringNumberBy_le_card
      (X := X.map ⟨(w + ·), add_right_injective w⟩) <| by
        rintro _ ⟨s, hs, rfl⟩; obtain ⟨x, hxX, l, hl, hxl⟩ := mem_iUnion₂.mp (hX hs)
        exact mem_iUnion₂.mpr ⟨w + x, Finset.mem_map_of_mem _ hxX, l, hl, by
          change (w + x) + l = w + s; rw [add_assoc, show x + l = s from hxl]⟩).trans (by simp)
  exact le_antisymm (hle v K) (by simpa [vadd_vadd] using hle (-v) (v +ᵥ K))

theorem coveringNumberBy_vadd_right {E : Type*} [AddCommGroup E] (v : E) (K L : Set E) :
    coveringNumberBy K (v +ᵥ L) = coveringNumberBy K L := by
  have hle : ∀ (w : E) (T : Set E), coveringNumberBy K (w +ᵥ T) ≤ coveringNumberBy K T :=
    fun w T ↦ le_iInf₂ fun X hX ↦ (coveringNumberBy_le_card
      (X := X.map ⟨(· - w), sub_left_injective⟩) fun k hk ↦ by
        obtain ⟨x, hxX, t, ht, hxt⟩ := mem_iUnion₂.mp (hX hk)
        exact mem_iUnion₂.mpr ⟨x - w, Finset.mem_map_of_mem _ hxX, w +ᵥ t, ⟨t, ht, rfl⟩, by
          change (x - w) + (w + t) = k; rw [← show x + t = k from hxt]; abel⟩).trans (by simp)
  exact le_antisymm (hle v L) (by simpa [vadd_vadd] using hle (-v) (v +ᵥ L))

theorem coveringNumberBy_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {r : ℝ} (hr : r ≠ 0) (K L : Set E) :
    coveringNumberBy (r • K) (r • L) = coveringNumberBy K L := by
  let e : E ≃ᵃ[ℝ] E := (LinearEquiv.smulOfUnit (Units.mk0 r hr)).toAffineEquiv
  have hset : ∀ S : Set E, e '' S = r • S := fun S ↦ by
    ext y; simp [e, mem_smul_set, LinearEquiv.smulOfUnit, Units.smul_def]
  simpa [hset] using coveringNumberBy_image e K L

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

private lemma map_ray_cae (e : E ≃ᴬ[ℝ] F) (x p : E) (t : ℝ) :
    e (x + t • (x - p)) = e x + t • (e x - e p) := by
  have h1 : e (t • (x - p) +ᵥ x) = e.linear (t • (x - p)) +ᵥ e x := e.map_vadd x (t • (x - p))
  have h2 : e x - e p = e.linear (x - p) := by
    have h := e.map_vadd p (x - p); simp only [vadd_eq_add, sub_add_cancel] at h
    exact (eq_sub_of_add_eq h.symm).symm
  rw [add_comm x (t • (x - p))]; simpa [vadd_eq_add, map_smul, h2, add_comm] using h1

/-- `Convex.IsPointIlluminatedBy` is invariant under continuous affine equivalences. -/
theorem isPointIlluminatedBy_image (e : E ≃ᴬ[ℝ] F) (K : Set E) (x p : E) :
    IsPointIlluminatedBy (e '' K) (e x) (e p) ↔ IsPointIlluminatedBy K x p := by
  have hi : interior (e '' K) = e '' interior K := (e.toHomeomorph.image_interior K).symm
  simp only [isPointIlluminatedBy_iff, hi]
  refine ⟨fun ⟨t, ht, hm⟩ ↦ ?_, fun ⟨t, ht, hm⟩ ↦ ⟨t, ht, map_ray_cae e x p t ▸ ⟨_, hm, rfl⟩⟩⟩
  rw [← map_ray_cae e x p t] at hm; obtain ⟨y, hy, hyEq⟩ := hm
  exact ⟨t, ht, e.injective hyEq ▸ hy⟩

/-- `Convex.PointIlluminates` is invariant under continuous affine equivalences. -/
theorem pointIlluminates_image (e : E ≃ᴬ[ℝ] F) (P K : Set E) :
    PointIlluminates (e '' P) (e '' K) ↔ PointIlluminates P K := by
  have hfr : frontier (e '' K) = e '' frontier K := (e.toHomeomorph.image_frontier K).symm
  simp only [pointIlluminates_iff, hfr]
  constructor
  · intro h x hx; obtain ⟨_, ⟨p, hp, rfl⟩, hill⟩ := h (e x) ⟨x, hx, rfl⟩
    exact ⟨p, hp, (isPointIlluminatedBy_image e K x p).mp hill⟩
  · rintro h _ ⟨x, hx, rfl⟩; obtain ⟨p, hp, hill⟩ := h x hx
    exact ⟨e p, ⟨p, hp, rfl⟩, (isPointIlluminatedBy_image e K x p).mpr hill⟩

/-- `Convex.ExteriorPointIlluminates` is invariant under continuous affine equivalences. -/
theorem exteriorPointIlluminates_image (e : E ≃ᴬ[ℝ] F) (P K : Set E) :
    ExteriorPointIlluminates (e '' P) (e '' K) ↔ ExteriorPointIlluminates P K := by
  rw [exteriorPointIlluminates_iff, exteriorPointIlluminates_iff, pointIlluminates_image]
  refine and_congr ⟨fun h p hp hm ↦ h ⟨p, hp, rfl⟩ ⟨p, hm, rfl⟩, ?_⟩ Iff.rfl
  rintro h _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩; exact h hp (e.injective hEq ▸ hq)

private lemma pointIlluminationNumber_image_le (e : E ≃ᴬ[ℝ] F) (K : Set E) :
    pointIlluminationNumber (e '' K) ≤ pointIlluminationNumber K :=
  le_iInf₂ fun P hP ↦ by
    let Q : Finset F := P.map e.toEquiv.toEmbedding
    have hQ : ExteriorPointIlluminates (Q : Set F) (e '' K) :=
      (show (Q : Set F) = e '' (P : Set E) by simp [Q, Finset.coe_map]) ▸
        (exteriorPointIlluminates_image e (P : Set E) K).mpr hP
    exact (pointIlluminationNumber_le_card hQ).trans (by simp [Q])

/-- `Convex.pointIlluminationNumber` is invariant under continuous affine equivalences. -/
theorem pointIlluminationNumber_image (e : E ≃ᴬ[ℝ] F) (K : Set E) :
    pointIlluminationNumber (e '' K) = pointIlluminationNumber K := by
  refine le_antisymm (pointIlluminationNumber_image_le e K) ?_
  have hb := pointIlluminationNumber_image_le e.symm (e '' K)
  rwa [show e.symm '' (e '' K) = K by ext x; simp] at hb

theorem natPointIlluminationNumber_image (e : E ≃ᴬ[ℝ] F) (K : Set E) :
    natPointIlluminationNumber (e '' K) = natPointIlluminationNumber K := by
  simp [natPointIlluminationNumber_def, pointIlluminationNumber_image]
end Invariance

section TranslationInvariance
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]

theorem isPointIlluminatedBy_vadd_iff (v : E) (K : Set E) (x p : E) :
    IsPointIlluminatedBy (v +ᵥ K) (v + x) (v + p) ↔ IsPointIlluminatedBy K x p :=
  isPointIlluminatedBy_image (ContinuousAffineEquiv.constVAdd ℝ E v) K x p

theorem pointIlluminates_vadd_iff (v : E) (P K : Set E) :
    PointIlluminates (v +ᵥ P) (v +ᵥ K) ↔ PointIlluminates P K :=
  pointIlluminates_image (ContinuousAffineEquiv.constVAdd ℝ E v) P K

theorem exteriorPointIlluminates_vadd_iff (v : E) (P K : Set E) :
    ExteriorPointIlluminates (v +ᵥ P) (v +ᵥ K) ↔ ExteriorPointIlluminates P K :=
  exteriorPointIlluminates_image (ContinuousAffineEquiv.constVAdd ℝ E v) P K

theorem pointIlluminationNumber_vadd (v : E) (K : Set E) :
    pointIlluminationNumber (v +ᵥ K) = pointIlluminationNumber K :=
  pointIlluminationNumber_image (ContinuousAffineEquiv.constVAdd ℝ E v) K

theorem natPointIlluminationNumber_vadd (v : E) (K : Set E) :
    natPointIlluminationNumber (v +ᵥ K) = natPointIlluminationNumber K := by
  simp [natPointIlluminationNumber_def, pointIlluminationNumber_vadd]
end TranslationInvariance

/-- In finite-dimensional real normed spaces, `Convex.pointIlluminationNumber` is invariant under
every affine equivalence `e : E ≃ᵃ[ℝ] F`. -/
theorem pointIlluminationNumber_image_affineEquiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃ᵃ[ℝ] F) (K : Set E) :
    pointIlluminationNumber (e '' K) = pointIlluminationNumber K :=
  pointIlluminationNumber_image e.toContinuousAffineEquiv K

section LineIntersection
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

/-- Geometric line-intersection characterization of point-source illumination for a convex set `K`:
for `p ∉ K` and `x ∈ frontier K`, `p` illuminates `x` iff the affine line through `p` and `x` meets
`interior K` outside the closed segment `[p, x]`. -/
theorem isPointIlluminatedBy_iff_line_inter_interior {K : Set E} (hK : Convex ℝ K)
    {p x : E} (hp : p ∉ K) (hx : x ∈ frontier K) :
    IsPointIlluminatedBy K x p ↔
      ∃ z ∈ (affineSpan ℝ {p, x} : Set E) ∩ interior K, z ∉ segment ℝ p x := by
  constructor
  · rintro ⟨t, ht, hmem⟩
    refine ⟨x + t • (x - p), ⟨?_, hmem⟩, fun ⟨a, b, ha, _, hab, hcomb⟩ ↦ ?_⟩
    · exact (show AffineMap.lineMap p x (1 + t) = x + t • (x - p) by
        rw [AffineMap.lineMap_apply_module]; module) ▸
        AffineMap.lineMap_mem_affineSpan_pair (1 + t) p x
    · have hne : x ≠ p := by rintro rfl; rw [sub_self, smul_zero, add_zero] at hmem; exact hx.2 hmem
      have hba : b = 1 - a := by linarith
      subst hba
      have hsub : (t + a) • (x - p) = 0 := by
        calc (t + a) • (x - p) = -(a • p + (1 - a) • x - (x + t • (x - p))) := by module
          _ = 0 := by rw [sub_eq_zero.mpr hcomb, neg_zero]
      exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by linarith)))
  · rintro ⟨z, ⟨hz_span, hz_int⟩, hz_seg⟩
    obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_span
    have hnotIcc : s ∉ Icc (0 : ℝ) 1 := fun hIcc ↦ hz_seg ⟨1 - s, s, sub_nonneg.mpr hIcc.2,
      hIcc.1, sub_add_cancel 1 s, by simpa [AffineMap.lineMap_apply_module] using hs⟩
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotIcc
    rcases hnotIcc with hs_neg | hs_gt
    · exfalso; have hdenom : 0 < 1 - s := by linarith
      have hp_eq : (1 / (1 - s)) • z + (-s / (1 - s)) • x = p := by
        rw [show z = (1 - s) • p + s • x by simpa [AffineMap.lineMap_apply_module] using hs.symm,
          smul_add, smul_smul, smul_smul, one_div_mul_cancel hdenom.ne', one_smul, add_assoc,
          ← add_smul, show 1 / (1 - s) * s + -s / (1 - s) = 0 by ring, zero_smul, add_zero]
      exact hp (interior_subset (hp_eq ▸ hK.combo_interior_closure_mem_interior hz_int hx.1
        (by positivity) (div_nonneg (by linarith) hdenom.le) (by field_simp [hdenom.ne']; ring)))
    · exact ⟨s - 1, sub_pos.mpr hs_gt, by
        rwa [show x + (s - 1) • (x - p) = z by rw [← hs, AffineMap.lineMap_apply_module]; module]⟩

/-- Geometric line-intersection characterization of exterior point-source illumination for a convex
set `K`. -/
theorem exteriorPointIlluminates_iff_line_inter_interior {K P : Set E} (hK : Convex ℝ K) :
    ExteriorPointIlluminates P K ↔
      P ⊆ Kᶜ ∧ ∀ x ∈ frontier K, ∃ p ∈ P,
        ∃ z ∈ (affineSpan ℝ {p, x} : Set E) ∩ interior K, z ∉ segment ℝ p x := by
  rw [exteriorPointIlluminates_iff, pointIlluminates_iff]
  exact and_congr_right fun hP ↦ forall₂_congr fun x hx ↦ exists_congr fun p ↦
    and_congr_right fun hp ↦ isPointIlluminatedBy_iff_line_inter_interior hK (hP hp) hx
end LineIntersection

/-! ### 2. Concrete nontrivial witnesses on `ℝ` -/

section ConcreteWitnesses

/-- Positive witness: `2` illuminates the right endpoint `1` of `[-1, 1]`. -/
theorem isPointIlluminatedBy_Icc_neg_one_one_right :
    IsPointIlluminatedBy (Icc (-1 : ℝ) 1) 1 2 :=
  ⟨1 / 2, by norm_num, by rw [interior_Icc]; norm_num⟩

/-- Negative witness: `2` does not illuminate the left endpoint `-1` of `[-1, 1]`. -/
theorem not_isPointIlluminatedBy_Icc_neg_one_one_left :
    ¬ IsPointIlluminatedBy (Icc (-1 : ℝ) 1) (-1) 2 := by
  rintro ⟨t, ht, hm⟩; rw [interior_Icc, Set.mem_Ioo, smul_eq_mul] at hm; linarith

/-- Positive witness: `{-2, 2}` exterior point-illuminates `[-1, 1]`. -/
theorem exteriorPointIlluminates_Icc_neg_one_one :
    ExteriorPointIlluminates ({-2, 2} : Set ℝ) (Icc (-1 : ℝ) 1) := by
  refine ⟨fun p hp ↦ by rcases hp with rfl | rfl <;> simp, fun x hx ↦ ?_⟩
  rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  rcases hx with rfl | rfl
  · exact ⟨-2, by simp, 1 / 2, by norm_num, by rw [interior_Icc]; norm_num⟩
  · exact ⟨2, by simp, isPointIlluminatedBy_Icc_neg_one_one_right⟩

/-- Negative witness: `{2}` does not point-illuminate `[-1, 1]`. -/
theorem not_pointIlluminates_singleton_Icc_neg_one_one :
    ¬ PointIlluminates ({2} : Set ℝ) (Icc (-1 : ℝ) 1) := fun h ↦ by
  obtain ⟨p, hp, hill⟩ := h (-1) (by rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; simp)
  exact not_isPointIlluminatedBy_Icc_neg_one_one_left (mem_singleton_iff.mp hp ▸ hill)

/-- Negative witness: `{2}` does not exterior point-illuminate `[-1, 1]`. -/
theorem not_exteriorPointIlluminates_singleton_Icc_neg_one_one :
    ¬ ExteriorPointIlluminates ({2} : Set ℝ) (Icc (-1 : ℝ) 1) :=
  fun h ↦ not_pointIlluminates_singleton_Icc_neg_one_one h.2

/-- Exact point illumination number of the symmetric interval `[-1, 1] ⊆ ℝ`. -/
theorem pointIlluminationNumber_Icc_neg_one_one :
    pointIlluminationNumber (Icc (-1 : ℝ) 1) = 2 := by
  refine le_antisymm ?_ (le_iInf₂ fun P hP ↦ ?_)
  · let P : Finset ℝ := {-2, 2}
    have hP : ExteriorPointIlluminates (P : Set ℝ) (Icc (-1 : ℝ) 1) := by
      simpa [P] using exteriorPointIlluminates_Icc_neg_one_one
    exact (pointIlluminationNumber_le_card hP).trans
      (by rw [show P.card = 2 from Finset.card_pair (by norm_num)]; rfl)
  · obtain ⟨p, hp, t₁, ht₁, hm₁⟩ :=
      hP.2 (-1) (by rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; simp)
    obtain ⟨q, hq, t₂, ht₂, hm₂⟩ :=
      hP.2 1 (by rw [frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; simp)
    rw [interior_Icc, Set.mem_Ioo, smul_eq_mul] at hm₁ hm₂
    exact_mod_cast Finset.one_lt_card.mpr ⟨p, hp, q, hq, by
      have : p < -1 := by nlinarith
      have : 1 < q := by nlinarith
      linarith⟩

/-- Every nontrivial compact interval `[a, b] ⊆ ℝ` (`a < b`) has point illumination number `2`. -/
theorem pointIlluminationNumber_Icc {a b : ℝ} (hab : a < b) :
    pointIlluminationNumber (Icc a b) = 2 := by
  let e : ℝ ≃ᵃ[ℝ] ℝ :=
    (LinearEquiv.smulOfUnit (Units.mk0 ((b - a) / 2) (by linarith))).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ ℝ ((a + b) / 2))
  have himg : e '' Icc (-1 : ℝ) 1 = Icc a b := by
    ext y
    have he : ∀ x : ℝ, e x = (a + b) / 2 + (b - a) / 2 * x := fun x ↦ by
      simp [e, vadd_eq_add, LinearEquiv.smulOfUnit, Units.smul_def]
    simp only [Set.mem_image, Set.mem_Icc, he]
    exact ⟨fun ⟨x, ⟨hx₁, hx₂⟩, hEq⟩ ↦ hEq ▸ ⟨by nlinarith, by nlinarith⟩, fun ⟨hy₁, hy₂⟩ ↦
      ⟨(2 * y - (a + b)) / (b - a), ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
        (div_le_iff₀ (by linarith)).mpr (by linarith)⟩, by
        field_simp [sub_ne_zero.mpr hab.ne']; ring⟩⟩
  rw [← himg, pointIlluminationNumber_image_affineEquiv e, pointIlluminationNumber_Icc_neg_one_one]
end ConcreteWitnesses

/-! ### 3. Qualitative and quantitative homothety-to-illumination bridges -/

section QualitativeBridge

private lemma exists_radius_exteriorPointIlluminates_of_frontier_subset_iUnion_vadd_interior
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {K : Set E} (hK_comp : IsCompact K) {x : ι → E} (hx : ∀ i, x i ≠ 0)
    (hcov : frontier K ⊆ ⋃ i : ι, x i +ᵥ interior K) :
    ∃ R₀ > (0 : ℝ), ∀ ⦃R : ℝ⦄, R₀ ≤ R →
      ExteriorPointIlluminates (Set.range fun i : ι ↦ R • x i) K := by
  classical
  cases nonempty_fintype ι
  by_cases hι : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨fun _ ⟨i, _⟩ ↦ (IsEmpty.false i).elim,
      fun _ hw ↦ let ⟨i, _⟩ := mem_iUnion.mp (hcov hw); (IsEmpty.false i).elim⟩⟩
  · have : Nonempty ι := not_isEmpty_iff.mp hι
    obtain ⟨M, hM⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : ι ↦ ‖x i‖)
    have hm_pos : 0 < m :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ norm_pos_iff.mpr (hx i)
    let R_ext : ℝ := (max M 0 + 1) / m
    have hR_ext_pos : 0 < R_ext := by positivity
    have hext : ∀ ⦃R : ℝ⦄, R_ext ≤ R → (Set.range fun i : ι ↦ R • x i) ⊆ Kᶜ := by
      rintro R hR _ ⟨i, rfl⟩ hmem
      have hR_nn : 0 ≤ R := hR_ext_pos.le.trans hR
      have h1 : ‖R • x i‖ ≤ max M 0 :=
        (mem_closedBall_zero_iff.mp (hM hmem)).trans (le_max_left M 0)
      have h2 : max M 0 + 1 ≤ ‖R • x i‖ := by
        rw [norm_smul, Real.norm_of_nonneg hR_nn]
        calc max M 0 + 1 = R_ext * m := by simp only [R_ext]; field_simp [hm_pos.ne']
          _ ≤ R * ‖x i‖ := mul_le_mul hR (Finset.inf'_le _ (Finset.mem_univ i)) hm_pos.le hR_nn
      linarith
    by_cases hfr_ne : (frontier K).Nonempty
    · have hdelta : ∀ z ∈ frontier K, ∃ i : ι, ∃ δ > (0 : ℝ),
          ∀ s ∈ Ioo (-δ) δ, ∀ w ∈ Metric.ball z δ, (1 + s) • (w - x i) ∈ interior K := by
        intro z hz; obtain ⟨i, y, hy_int, hy_eq⟩ := mem_iUnion.mp (hcov hz)
        let f : ℝ × E → E := fun p ↦ (1 + p.1) • (p.2 - x i)
        have hf : Continuous f :=
          (continuous_const.add continuous_fst).smul (continuous_snd.sub continuous_const)
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hf) (0, z)
          (by simpa [f, ← eq_sub_of_add_eq' hy_eq] using hy_int)
        refine ⟨i, δ, hδ_pos, fun s hs w hw ↦ hδ_sub (show (s, w) ∈ Metric.ball (0, z) δ from ?_)⟩
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; exact hs, hw⟩
      have hfr_comp : IsCompact (frontier K) := hK_comp.of_isClosed_subset isClosed_frontier
        (by simpa [hK_comp.isClosed.closure_eq] using frontier_subset_closure (s := K))
      choose idx delta hdelta_pos hdelta_prop using fun z : frontier K ↦ hdelta z.val z.property
      obtain ⟨S, hS_cov⟩ := hfr_comp.elim_finite_subcover
        (fun z : frontier K ↦ Metric.ball z.val (delta z)) (fun _ ↦ Metric.isOpen_ball)
        (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hdelta_pos ⟨z, hz⟩)⟩)
      have hS_ne : S.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        obtain ⟨z, hz⟩ := hfr_ne; simpa [h] using hS_cov hz
      let δ_min : ℝ := S.inf' hS_ne delta
      have hδ_min_pos : 0 < δ_min := (Finset.lt_inf'_iff hS_ne).mpr fun z _ ↦ hdelta_pos z
      refine ⟨max (1 + 2 / δ_min) R_ext, lt_of_lt_of_le hR_ext_pos (le_max_right _ _),
        fun R hR ↦ ⟨hext ((le_max_right _ _).trans hR), fun w hw ↦ ?_⟩⟩
      obtain ⟨z, hzS, hwz⟩ := mem_iUnion₂.mp (hS_cov hw)
      have hR_ge : 1 + 2 / δ_min ≤ R := (le_max_left _ _).trans hR
      have hR_gt1 : 1 < R := lt_of_lt_of_le (lt_add_of_pos_right 1 (by positivity)) hR_ge
      let t : ℝ := 1 / (R - 1)
      have ht_pos : 0 < t := by positivity
      have ht_lt : t < delta z := by
        have h1 : t ≤ δ_min / 2 :=
          (div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)).mpr
            (by linarith [(div_le_iff₀ hδ_min_pos).mp (by linarith : 2 / δ_min ≤ R - 1)])
        linarith [Finset.inf'_le delta hzS]
      refine ⟨R • x (idx z), ⟨idx z, rfl⟩, t, ht_pos, ?_⟩
      rw [add_smul_sub_eq_homothety w (x (idx z)) hR_gt1]
      exact hdelta_prop z t ⟨by linarith, ht_lt⟩ w hwz
    · rw [Set.not_nonempty_iff_eq_empty] at hfr_ne
      exact ⟨R_ext, hR_ext_pos, fun R hR ↦ ⟨hext hR, fun _ hw ↦ by simp [hfr_ne] at hw⟩⟩

/-- Qualitative interior-translate covering-to-illumination bridge: if a compact set `K` in a real
normed space is covered by finitely many translates `x i +ᵥ interior K` with all `x i ≠ 0`, then
there exists `R₀ > 0` such that `{R • x i | i}` exterior point-illuminates `K` for all `R ≥ R₀`. -/
theorem exists_radius_exteriorPointIlluminates_of_subset_iUnion_vadd_interior
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι]
    {K : Set E} (hK_comp : IsCompact K) {x : ι → E} (hx : ∀ i, x i ≠ 0)
    (hcov : K ⊆ ⋃ i : ι, x i +ᵥ interior K) :
    ∃ R₀ > (0 : ℝ), ∀ ⦃R : ℝ⦄, R₀ ≤ R →
      ExteriorPointIlluminates (Set.range fun i : ι ↦ R • x i) K :=
  exists_radius_exteriorPointIlluminates_of_frontier_subset_iUnion_vadd_interior hK_comp hx
    (Subset.trans (by simpa [hK_comp.isClosed.closure_eq] using frontier_subset_closure (s := K))
      hcov)
end QualitativeBridge

section QuantitativeBridge
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E]

/-- Pointwise quantitative homothety-to-illumination lemma: if `K` is convex with `0 ∈ interior K`,
`ε ∈ (0, 1)`, `1 / ε < R`, and `z ∈ x +ᵥ ((1 - ε) • K)`, then `R • x` illuminates `z`. -/
theorem isPointIlluminatedBy_smul_of_mem_vadd_smul {K : Set E} (hK : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) {ε R : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hR : 1 / ε < R)
    {x z : E} (hz : z ∈ x +ᵥ ((1 - ε) • K)) : IsPointIlluminatedBy K z (R • x) := by
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz
  have h1_lt_R : 1 < R := lt_trans ((one_lt_div hε.1).mpr hε.2) hR
  have hR1 : 0 < R - 1 := sub_pos.mpr h1_lt_R
  refine ⟨1 / (R - 1), by positivity, ?_⟩
  rw [add_smul_sub_eq_homothety (x +ᵥ (1 - ε) • w) x h1_lt_R, vadd_eq_add, add_sub_cancel_left,
    smul_smul, show (1 + 1 / (R - 1)) * (1 - ε) = R * (1 - ε) / (R - 1) by
      field_simp [hR1.ne']; ring]
  let lam : ℝ := R * (1 - ε) / (R - 1)
  have hlam_pos : 0 < lam := div_pos (mul_pos (by linarith) (sub_pos.mpr hε.2)) hR1
  have hlam_lt : lam < 1 := (div_lt_one hR1).mpr (by linarith [(div_lt_iff₀ hε.1).mp hR])
  simpa [lam] using hK.combo_interior_self_mem_interior h0 hw (sub_pos.mpr hlam_lt) hlam_pos.le
    (sub_add_cancel 1 lam)

/-- Quantitative exteriority criterion: if `K` is convex with `0 ∈ interior K`, `ε ∈ (0, 1)`,
`1 / ε < R`, and `x +ᵥ ((1 - ε) • K)` meets `frontier K`, then `R • x ∉ K`. -/
theorem smul_not_mem_of_mem_frontier_of_subset_vadd_smul {K : Set E} (hK : Convex ℝ K)
    (h0 : (0 : E) ∈ interior K) {ε R : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hR : 1 / ε < R)
    {x z : E} (hz_fr : z ∈ frontier K) (hz_mem : z ∈ x +ᵥ ((1 - ε) • K)) : R • x ∉ K := by
  intro hRx; obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hz_mem
  have h1_lt_R : 1 < R := lt_trans ((one_lt_div hε.1).mpr hε.2) hR
  have hR_pos : 0 < R := by linarith
  have h1R_pos : 0 < 1 - 1 / R := sub_pos.mpr ((div_lt_one hR_pos).mpr h1_lt_R)
  have hinv : 1 / R < ε := (div_lt_iff₀ hR_pos).mpr (by linarith [(div_lt_iff₀ hε.1).mp hR])
  let lam : ℝ := (1 - ε) / (1 - 1 / R)
  have hu : lam • w ∈ interior K := by
    simpa [lam] using hK.combo_interior_self_mem_interior h0 hw
      (sub_pos.mpr ((div_lt_one h1R_pos).mpr (by linarith)))
      (div_pos (sub_pos.mpr hε.2) h1R_pos).le (sub_add_cancel 1 lam)
  have hz_eq : (1 / R) • (R • x) + (1 - 1 / R) • (lam • w) = x +ᵥ (1 - ε) • w := by
    rw [smul_smul, smul_smul, one_div_mul_cancel hR_pos.ne', one_smul, vadd_eq_add,
      mul_div_cancel₀ _ h1R_pos.ne']
  have hz_int : x +ᵥ (1 - ε) • w ∈ interior K :=
    hz_eq ▸ hK.combo_self_interior_mem_interior hRx hu (by positivity) h1R_pos (add_sub_cancel _ _)
  exact hz_fr.2 hz_int

/-- Quantitative `(1 - ε)`-homothety bridge (point illumination): if a closed convex set `K` with
`0 ∈ interior K` is covered by `x i +ᵥ ((1 - ε) • K)`, then `{R • x i | i}` illuminates `K` for
every `R > 1 / ε`. -/
theorem pointIlluminates_range_smul_of_subset_iUnion {ι : Type*} {K : Set E}
    (hK : Convex ℝ K) (hK_closed : IsClosed K) (h0 : (0 : E) ∈ interior K)
    {ε R : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hR : 1 / ε < R)
    {x : ι → E} (hcov : K ⊆ ⋃ i : ι, x i +ᵥ ((1 - ε) • K)) :
    PointIlluminates (Set.range fun i : ι ↦ R • x i) K := fun z hz ↦ by
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hK_closed.closure_eq ▸ frontier_subset_closure hz))
  exact ⟨R • x i, ⟨i, rfl⟩, isPointIlluminatedBy_smul_of_mem_vadd_smul hK h0 hε hR hi⟩

/-- Quantitative `(1 - ε)`-homothety bridge (exterior illumination after removing points in `K`):
for every `R > 1 / ε`, `(Set.range (R • x ·)) \ K` exterior point-illuminates `K`. -/
theorem exteriorPointIlluminates_range_smul_diff_of_subset_iUnion {ι : Type*} {K : Set E}
    (hK : Convex ℝ K) (hK_closed : IsClosed K) (h0 : (0 : E) ∈ interior K)
    {ε R : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hR : 1 / ε < R)
    {x : ι → E} (hcov : K ⊆ ⋃ i : ι, x i +ᵥ ((1 - ε) • K)) :
    ExteriorPointIlluminates ((Set.range fun i : ι ↦ R • x i) \ K) K :=
  ⟨fun _ h ↦ h.2, fun z hz ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov (hK_closed.closure_eq ▸ frontier_subset_closure hz))
    exact ⟨R • x i, ⟨⟨i, rfl⟩, smul_not_mem_of_mem_frontier_of_subset_vadd_smul hK h0 hε hR hz hi⟩,
      isPointIlluminatedBy_smul_of_mem_vadd_smul hK h0 hε hR hi⟩⟩

/-- Quantitative `(1 - ε)`-homothety bridge (exterior illumination): assuming additionally that
`∀ i, R • x i ∉ K`, the full set `Set.range (R • x ·)` exterior point-illuminates `K`. -/
theorem exteriorPointIlluminates_range_smul_of_subset_iUnion {ι : Type*} {K : Set E}
    (hK : Convex ℝ K) (hK_closed : IsClosed K) (h0 : (0 : E) ∈ interior K)
    {ε R : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (hR : 1 / ε < R)
    {x : ι → E} (hcov : K ⊆ ⋃ i : ι, x i +ᵥ ((1 - ε) • K))
    (hext : ∀ i : ι, R • x i ∉ K) : ExteriorPointIlluminates (Set.range fun i : ι ↦ R • x i) K :=
  ⟨fun _ ⟨i, hEq⟩ ↦ hEq ▸ hext i,
    pointIlluminates_range_smul_of_subset_iUnion hK hK_closed h0 hε hR hcov⟩
end QuantitativeBridge

/-! ### 4. Boltyanski--Martini--Soltan equivalence -/

section BMS
variable {E : Type*} [Nontrivial E] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Boltyanski--Martini--Soltan equivalence**: for a compact convex body `K` in a nontrivial real
normed space `E` and any `m : ℕ`, the following four conditions are equivalent:
1. `pointIlluminationNumber K ≤ m`;
2. `coveringNumberBy K (interior K) ≤ m`;
3. `K` is covered by `≤ m` translates of `lam • K` for a single `lam ∈ (0, 1)`;
4. `K` is covered by `k ≤ m` smaller homothetic copies `x i +ᵥ (lam i • K)` (`lam i ∈ (0, 1)`). -/
theorem boltyanski_martini_soltan_tfae {K : Set E} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) (m : ℕ) :
    List.TFAE [
      pointIlluminationNumber K ≤ (m : ℕ∞),
      coveringNumberBy K (interior K) ≤ (m : ℕ∞),
      ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ X : Finset E, X.card ≤ m ∧ K ⊆ ⋃ x ∈ X, (x +ᵥ (lam • K)),
      ∃ (k : ℕ) (lam : Fin k → ℝ) (x : Fin k → E),
        k ≤ m ∧ (∀ i, lam i ∈ Ioo (0 : ℝ) 1) ∧ K ⊆ ⋃ i, (x i +ᵥ (lam i • K))
    ] := by
  classical
  tfae_have 1 → 3 := by
    intro hle; obtain ⟨P, hP_card, hP_ext⟩ := pointIlluminationNumber_le_coe_iff.mp hle
    have hP_ne : P.Nonempty := by
      obtain ⟨x, hx⟩ :=
        frontier_nonempty_of_isCompact_nonempty hK_comp (hK_int.mono interior_subset)
      obtain ⟨p, hp, _⟩ := hP_ext.2 x hx; exact ⟨p, hp⟩
    let U : {q : E × ℝ // q.1 ∈ P ∧ 0 < q.2} → Set E :=
      fun q ↦ {w : E | w + q.val.2 • (w - q.val.1) ∈ interior K}
    obtain ⟨S, hS_cov⟩ := hK_comp.elim_finite_subcover U
      (fun _ ↦ isOpen_interior.preimage
        (continuous_id.add (continuous_const.smul (continuous_id.sub continuous_const))))
      fun z hz ↦ by
        by_cases hz_int : z ∈ interior K
        · obtain ⟨p, hp⟩ := hP_ne
          have hc : Continuous (fun t : ℝ ↦ z + t • (z - p)) :=
            continuous_const.add (continuous_id.smul continuous_const)
          obtain ⟨δ, hδ_pos, hδ⟩ :=
            Metric.isOpen_iff.mp (isOpen_interior.preimage hc) 0 (by simpa using hz_int)
          refine mem_iUnion.mpr ⟨⟨(p, δ / 2), hp, by positivity⟩, hδ ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith
        · obtain ⟨p, hp, t, ht, hm⟩ := hP_ext.2 z ⟨subset_closure hz, hz_int⟩
          exact mem_iUnion.mpr ⟨⟨(p, t), hp, ht⟩, hm⟩
    have hS_ne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      obtain ⟨z, hz⟩ := hK_int.mono interior_subset; simpa [h] using hS_cov hz
    let t₀ : ℝ := S.inf' hS_ne (fun q ↦ q.val.2)
    have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff hS_ne).mpr fun q _ ↦ q.property.2
    let lam : ℝ := 1 / (1 + t₀)
    refine ⟨lam, ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩,
      P.image (fun p ↦ (1 - lam) • p), Finset.card_image_le.trans hP_card, fun z hz ↦ ?_⟩
    obtain ⟨q, hqS, hzq⟩ := mem_iUnion₂.mp (hS_cov hz)
    have hz_t0 : z + t₀ • (z - q.val.1) ∈ interior K := by
      have hseg := hK_conv.add_smul_sub_mem_interior hz hzq
        ⟨div_pos ht₀_pos q.property.2,
          (div_le_one q.property.2).mpr (Finset.inf'_le (fun q ↦ q.val.2) hqS)⟩
      rwa [show z + (t₀ / q.val.2) • ((z + q.val.2 • (z - q.val.1)) - z) = z + t₀ • (z - q.val.1) by
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ q.property.2.ne']] at hseg
    refine mem_iUnion₂.mpr ⟨(1 - lam) • q.val.1, Finset.mem_image_of_mem _ q.property.1,
      lam • (z + t₀ • (z - q.val.1)), ⟨_, interior_subset hz_t0, rfl⟩, ?_⟩
    have h1t : 1 + t₀ ≠ 0 := by linarith
    change (1 - lam) • q.val.1 + lam • (z + t₀ • (z - q.val.1)) = z
    rw [show 1 - lam = lam * t₀ by simp only [lam]; field_simp [h1t]; ring]
    calc (lam * t₀) • q.val.1 + lam • (z + t₀ • (z - q.val.1)) = (lam + lam * t₀) • z := by module
      _ = z := by rw [show lam + lam * t₀ = 1 by simp only [lam]; field_simp [h1t], one_smul]
  tfae_have 3 → 4 := fun ⟨lam, hlam, X, hX_card, hcov⟩ ↦
    ⟨X.card, fun _ ↦ lam, fun i ↦ (X.equivFin.symm i : E), hX_card, fun _ ↦ hlam, fun z hz ↦ by
      obtain ⟨x, hxX, hzx⟩ := mem_iUnion₂.mp (hcov hz)
      exact mem_iUnion.mpr ⟨X.equivFin ⟨x, hxX⟩, by simpa using hzx⟩⟩
  tfae_have 4 → 2 := fun ⟨k, lam, x, hk, hlam, hcov⟩ ↦ by
    obtain ⟨c, hc⟩ := hK_int
    refine (coveringNumberBy_le_card
      (X := Finset.univ.image (fun i : Fin k ↦ x i - (1 - lam i) • c)) fun z hz ↦ ?_).trans
      (by exact_mod_cast (Finset.card_image_le.trans (by simp)).trans hk)
    obtain ⟨i, _, ⟨w, hw, rfl⟩, rfl⟩ := mem_iUnion.mp (hcov hz)
    exact mem_iUnion₂.mpr ⟨x i - (1 - lam i) • c, Finset.mem_image_of_mem _ (Finset.mem_univ i),
      lam i • w + (1 - lam i) • c,
      hK_conv.combo_self_interior_mem_interior hw hc (hlam i).1.le (sub_pos.mpr (hlam i).2)
        (add_sub_cancel _ _), by simp only [vadd_eq_add]; abel⟩
  tfae_have 2 → 1 := fun hle ↦ by
    obtain ⟨X, hX_card, hX_cov⟩ := coveringNumberBy_le_coe_iff.mp hle
    let Y : Finset E := X.erase 0
    have hY_cov : frontier K ⊆ ⋃ v : Y, (v : E) +ᵥ interior K := fun z hz ↦ by
      obtain ⟨v, hvX, hzv⟩ :=
        mem_iUnion₂.mp (hX_cov (hK_comp.isClosed.closure_eq ▸ frontier_subset_closure hz))
      have hv0 : v ≠ 0 := by rintro rfl; rw [zero_vadd] at hzv; exact hz.2 hzv
      exact mem_iUnion.mpr ⟨⟨v, Finset.mem_erase.mpr ⟨hv0, hvX⟩⟩, hzv⟩
    obtain ⟨R₀, _, hR⟩ :=
      exists_radius_exteriorPointIlluminates_of_frontier_subset_iUnion_vadd_interior
        hK_comp (fun v : Y ↦ (Finset.mem_erase.mp v.property).1) hY_cov
    let P : Finset E := Y.image (fun v ↦ R₀ • v)
    have hP_coe : (P : Set E) = Set.range (fun v : Y ↦ R₀ • (v : E)) := by
      ext y; simp [P, Set.mem_smul_set]
    exact (pointIlluminationNumber_le_card (hP_coe ▸ hR le_rfl)).trans
      (by exact_mod_cast Finset.card_image_le.trans (Finset.card_erase_le.trans hX_card))
  tfae_finish

/-- Equality of the point illumination number and interior-translate covering number for every
compact convex body `K` in a nontrivial real normed space. -/
theorem pointIlluminationNumber_eq_coveringNumber_interior {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    pointIlluminationNumber K = coveringNumberBy K (interior K) :=
  enat_eq_of_forall_le_coe_iff fun m ↦
    (boltyanski_martini_soltan_tfae hK_conv hK_comp hK_int m).out 1 2

/-- Every compact convex body in a nontrivial real normed space has finite point illumination
number. -/
theorem pointIlluminationNumber_lt_top {K : Set E}
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_int : (interior K).Nonempty) :
    pointIlluminationNumber K < ⊤ := by
  rw [pointIlluminationNumber_eq_coveringNumber_interior hK_conv hK_comp hK_int,
    coveringNumberBy_lt_top_iff]
  obtain ⟨c, hc⟩ := hK_int
  obtain ⟨S, hS⟩ := hK_comp.elim_finite_subcover (fun z : K ↦ ((z : E) - c) +ᵥ interior K)
    (fun _ ↦ isOpen_interior.vadd _)
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, ⟨c, hc, by simp [vadd_eq_add]⟩⟩
  classical
  exact ⟨S.image (fun z : K ↦ (z : E) - c), fun z hz ↦
    let ⟨y, hyS, hzy⟩ := mem_iUnion₂.mp (hS hz)
    mem_iUnion₂.mpr ⟨(y : E) - c, Finset.mem_image_of_mem _ hyS, hzy⟩⟩
end BMS

/-! ### 5. Hadwiger--Gohberg--Markus illumination conjecture -/

section HadwigerConjecture

/-- **Hadwiger--Gohberg--Markus Illumination Conjecture** in dimension `n`: every compact convex
body `K ⊆ EuclideanSpace ℝ (Fin n)` with nonempty interior has point illumination number at most
`2 ^ n`. Stated strictly as a (under standard Lean axioms) `Prop` hypothesis (never a
`megatheorem`).
-/
def HadwigerIlluminationConjecture (n : ℕ) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    Convex ℝ K → IsCompact K → (interior K).Nonempty →
    pointIlluminationNumber K ≤ (2 : ℕ∞) ^ n

theorem hadwigerIlluminationConjecture_def (n : ℕ) :
    HadwigerIlluminationConjecture n =
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
        pointIlluminationNumber K ≤ (2 : ℕ∞) ^ n) := rfl

@[simp, grind =] theorem hadwigerIlluminationConjecture_iff {n : ℕ} :
    HadwigerIlluminationConjecture n ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
        pointIlluminationNumber K ≤ (2 : ℕ∞) ^ n := Iff.rfl

/-- For `n ≠ 0`, `HadwigerIlluminationConjecture n` is equivalent to covering every compact convex
body by at most `2 ^ n` smaller homothetic copies with a common factor `lam ∈ (0, 1)`. -/
theorem hadwigerIlluminationConjecture_iff_smaller_homothetic_cover (n : ℕ) [NeZero n] :
    HadwigerIlluminationConjecture n ↔
      ∀ K : Set (EuclideanSpace ℝ (Fin n)), Convex ℝ K → IsCompact K → (interior K).Nonempty →
        ∃ lam ∈ Ioo (0 : ℝ) 1, ∃ X : Finset (EuclideanSpace ℝ (Fin n)),
          X.card ≤ 2 ^ n ∧ K ⊆ ⋃ x ∈ X, (x +ᵥ (lam • K)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, WithLp.toLp 2 (fun _ ↦ 1), fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, NeZero.pos n⟩) h
    norm_num at h0⟩⟩
  refine forall_congr' fun K ↦ forall_congr' fun hconv ↦ forall_congr' fun hcomp ↦
    forall_congr' fun hint ↦ ?_
  rw [show (2 : ℕ∞) ^ n = ((2 ^ n : ℕ) : ℕ∞) by norm_cast]
  exact (boltyanski_martini_soltan_tfae hconv hcomp hint (2 ^ n)).out 1 3

/-- Base case `n = 0` of the Hadwiger--Gohberg--Markus illumination conjecture. -/
theorem hadwigerIlluminationConjecture_zero : HadwigerIlluminationConjecture 0 := fun K _ _ h ↦ by
  have hK : K = univ := by
    ext x; obtain ⟨y, hy⟩ := h.mono interior_subset; simp [Subsingleton.elim x y, hy]
  rw [hK, pointIlluminationNumber_univ]; exact bot_le

/-- Base case `n = 1` of the Hadwiger--Gohberg--Markus illumination conjecture: every compact
convex body in `EuclideanSpace ℝ (Fin 1)` has point illumination number `2 = 2 ^ 1`. -/
theorem hadwigerIlluminationConjecture_one : HadwigerIlluminationConjecture 1 := by
  intro K hconv hcomp hint
  let eL : EuclideanSpace ℝ (Fin 1) ≃ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v 0, invFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; rw [Subsingleton.elim i 0], right_inv := fun _ ↦ rfl }
  let e : EuclideanSpace ℝ (Fin 1) ≃ᴬ[ℝ] ℝ := eL.toAffineEquiv.toContinuousAffineEquiv
  let S : Set ℝ := e '' K
  have hS_comp : IsCompact S := hcomp.image e.continuous
  have hS_ne : S.Nonempty := (hint.mono interior_subset).image e
  have hS_int : (interior S).Nonempty :=
    (show interior S = e '' interior K from (e.toHomeomorph.image_interior K).symm) ▸ hint.image e
  have hS_eq : S = Icc (sInf S) (sSup S) :=
    Subset.antisymm (fun _ hx ↦ ⟨csInf_le hS_comp.bddBelow hx, le_csSup hS_comp.bddAbove hx⟩)
      ((hconv.linear_image eL.toLinearMap).ordConnected.out
        (hS_comp.isClosed.csInf_mem hS_ne hS_comp.bddBelow)
        (hS_comp.isClosed.csSup_mem hS_ne hS_comp.bddAbove))
  have hab : sInf S < sSup S := by
    by_contra h; obtain ⟨x, hx⟩ := hS_int; rw [hS_eq] at hx
    rcases lt_or_eq_of_le (not_lt.mp h) with hlt | heq
    · rw [Icc_eq_empty (not_le.mpr hlt), interior_empty] at hx; exact hx
    · rw [heq, Set.Icc_self, interior_singleton] at hx; exact hx
  rw [← pointIlluminationNumber_image e K, show e '' K = S from rfl, hS_eq,
    pointIlluminationNumber_Icc hab]; norm_num
end HadwigerConjecture

/-! ### 6. Parallelotope illumination equality (`2 ^ n`) -/

section Parallelotopes

/-- Covering number of the `n`-dimensional unit cube `Metric.closedBall (0 : Fin n → ℝ) 1` by
translates of its interior equals `2 ^ n` (for all `n : ℕ`). -/
theorem coveringNumberBy_closedBall_pi_interior (n : ℕ) :
    coveringNumberBy (Metric.closedBall (0 : Fin n → ℝ) 1)
      (interior (Metric.closedBall (0 : Fin n → ℝ) 1)) = (2 : ℕ∞) ^ n := by
  classical
  let Q : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) 1
  change coveringNumberBy Q (interior Q) = (2 : ℕ∞) ^ n
  rw [interior_closedBall (0 : Fin n → ℝ) one_ne_zero]
  refine le_antisymm ?_ (le_iInf₂ fun X hX ↦ ?_)
  · let shift : (Fin n → Bool) → (Fin n → ℝ) := fun σ i ↦ if σ i then 1 / 2 else -(1 / 2)
    have hcov : Q ⊆ ⋃ c ∈ Finset.univ.image shift, (c +ᵥ Metric.ball (0 : Fin n → ℝ) 1) := by
      intro x hx
      let σ : Fin n → Bool := fun i ↦ decide (0 ≤ x i)
      refine mem_iUnion₂.mpr ⟨shift σ, Finset.mem_image_of_mem _ (Finset.mem_univ σ),
        x - shift σ, ?_, by simp [vadd_eq_add]⟩
      rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one]; intro i
      have hi : -1 ≤ x i ∧ x i ≤ 1 := abs_le.mp <| by
        simpa [Real.norm_eq_abs] using
          (pi_norm_le_iff_of_nonneg zero_le_one).mp (mem_closedBall_zero_iff.mp hx) i
      rw [Pi.sub_apply, Real.norm_eq_abs, abs_lt]
      by_cases hpos : 0 ≤ x i
      · simp [shift, σ, decide_eq_true_eq.mpr hpos]; constructor <;> linarith
      · simp [shift, σ, decide_eq_false hpos]; constructor <;> linarith
    exact (coveringNumberBy_le_card hcov).trans
      (by exact_mod_cast Finset.card_image_le.trans (by simp [Fintype.card_pi]))
  · let vtx : (Fin n → Bool) → (Fin n → ℝ) := fun σ i ↦ if σ i then 1 else -1
    have hvtx_mem : ∀ σ, vtx σ ∈ Q := fun σ ↦ by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; cases h : σ i <;> simp [vtx, h]
    choose f hfX hf_mem using fun σ : Fin n → Bool ↦ mem_iUnion₂.mp (hX (hvtx_mem σ))
    have hf_inj : Function.Injective f := by
      intro σ₁ σ₂ hEq; by_contra hne
      obtain ⟨i, hi⟩ : ∃ i : Fin n, σ₁ i ≠ σ₂ i := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨y₁, hy₁, h₁⟩ := hf_mem σ₁; obtain ⟨y₂, hy₂, h₂⟩ := hf_mem σ₂
      rw [hEq] at h₁
      have hbd : ∀ (σ : Fin n → Bool) (y : Fin n → ℝ), y ∈ Metric.ball (0 : Fin n → ℝ) 1 →
          f σ₂ +ᵥ y = vtx σ → |vtx σ i - f σ₂ i| < 1 := fun σ y hy heq ↦ by
        have hsub : vtx σ i - f σ₂ i = y i := by
          have := congr_fun heq i; simp only [vadd_eq_add, Pi.add_apply] at this; linarith
        simpa [Real.norm_eq_abs, hsub] using
          (pi_norm_lt_iff zero_lt_one).mp (mem_ball_zero_iff.mp hy) i
      have hd₁ := hbd σ₁ y₁ hy₁ h₁; have hd₂ := hbd σ₂ y₂ hy₂ h₂
      have hdiff : |vtx σ₁ i - vtx σ₂ i| = 2 := by
        cases h1 : σ₁ i <;> cases h2 : σ₂ i <;>
          first | exact (hi (h1.trans h2.symm)).elim | (simp [vtx, h1, h2]; norm_num)
      have htri : |vtx σ₁ i - vtx σ₂ i| ≤ |vtx σ₁ i - f σ₂ i| + |vtx σ₂ i - f σ₂ i| := by
        simpa [abs_sub_comm (f σ₂ i) (vtx σ₂ i)] using abs_sub_le (vtx σ₁ i) (f σ₂ i) (vtx σ₂ i)
      linarith
    exact_mod_cast (show 2 ^ n ≤ X.card by
      calc 2 ^ n = Fintype.card (Fin n → Bool) := by simp [Fintype.card_pi]
        _ ≤ X.card := by
          simpa using Fintype.card_le_of_injective (fun σ : Fin n → Bool ↦ (⟨f σ, hfX σ⟩ : X))
            fun _ _ hab ↦ hf_inj (congr_arg Subtype.val hab))

/-- Exact point illumination number of the unit cube `Metric.closedBall (0 : Fin n → ℝ) 1` (`2 ^ n`
for `n ≠ 0`). -/
theorem pointIlluminationNumber_closedBall_pi (n : ℕ) [NeZero n] :
    pointIlluminationNumber (Metric.closedBall (0 : Fin n → ℝ) 1) = (2 : ℕ∞) ^ n := by
  have : Nontrivial (Fin n → ℝ) := ⟨⟨0, fun _ ↦ 1, fun h ↦ by
    have h0 := congr_fun h ⟨0, NeZero.pos n⟩; norm_num at h0⟩⟩
  have hint : (interior (Metric.closedBall (0 : Fin n → ℝ) 1)).Nonempty := by
    rw [interior_closedBall (0 : Fin n → ℝ) one_ne_zero]
    exact ⟨0, Metric.mem_ball_self zero_lt_one⟩
  rw [pointIlluminationNumber_eq_coveringNumber_interior (convex_closedBall 0 1)
    (isCompact_closedBall 0 1) hint]
  exact coveringNumberBy_closedBall_pi_interior n

/-- Every `n`-dimensional affine parallelotope (`e '' Metric.closedBall (0 : Fin n → ℝ) 1` for an
affine equivalence `e : (Fin n → ℝ) ≃ᵃ[ℝ] E`) in any real normed space `E` has point illumination
number `2 ^ n` (`n ≠ 0`). -/
theorem pointIlluminationNumber_image_affineEquiv_closedBall_pi {E : Type*} {n : ℕ} [NeZero n]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : (Fin n → ℝ) ≃ᵃ[ℝ] E) :
    pointIlluminationNumber (e '' Metric.closedBall (0 : Fin n → ℝ) 1) = (2 : ℕ∞) ^ n := by
  rw [pointIlluminationNumber_image_affineEquiv e, pointIlluminationNumber_closedBall_pi n]

/-- Sharpness witness for `[Nontrivial E]` and `[NeZero n]`: in `Fin 0 → ℝ`, the unit cube
`Metric.closedBall (0 : Fin 0 → ℝ) 1` has point illumination number `0` (empty frontier) whereas its
interior-translate covering number is `1`. -/
theorem pointIlluminationNumber_closedBall_pi_zero_ne_coveringNumber :
    pointIlluminationNumber (Metric.closedBall (0 : Fin 0 → ℝ) 1) = 0 ∧
      coveringNumberBy (Metric.closedBall (0 : Fin 0 → ℝ) 1)
        (interior (Metric.closedBall (0 : Fin 0 → ℝ) 1)) = 1 := by
  have hQ : Metric.closedBall (0 : Fin 0 → ℝ) 1 = univ := by ext x; simp [Subsingleton.elim x 0]
  rw [hQ, interior_univ, pointIlluminationNumber_univ]
  exact ⟨rfl, coveringNumberBy_self_of_nonempty ⟨0, mem_univ 0⟩⟩
end Parallelotopes

end Convex
