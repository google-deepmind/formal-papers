module

public import PaperLib.Probability.PointProcess.ContinuumGibbs.Basic

/-!
# Georgii–Nguyen–Zessin Equations, DLR Equivalence, and Authorized Configurations
Georgii–Nguyen–Zessin (GNZ) theory for continuum Gibbs point processes with pair potentials
`φ : S → S → ℝ≥0∞`, activity `z : ℝ≥0`, and inverse temperature `β : ℝ≥0` on `PointConfig S`.

## Main declarations
- GNZ & `DLR ↔ GNZ`: `SatisfiesGNZ`, `lintegral_tsum_gibbsSpecMeasure`,
  `IsContinuumGibbsMeasure.satisfiesGNZ`, `tupleInternalEnergy`,
  `SatisfiesGNZ.lintegral_tsum_distinctTuples_eq`, `SatisfiesGNZ.isContinuumGibbsMeasure`,
  `isContinuumGibbsMeasure_iff_satisfiesGNZ`.
- Ruelle & Mayer bounds: `SatisfiesGNZ.lintegral_tsum_le`, `SatisfiesGNZ.lintegral_tsum_pts_le`,
  `SatisfiesGNZ.lintegral_tsum_distinctTuples_pts_le`,
  `SatisfiesGNZ.lintegral_one_sub_insertionBoltzmannFactor_window_le`.
- Authorized configurations: `IsAuthorizedPairConfig`, `authorizedPairConfigs`,
  `IsAuthorizedConfig`, `authorizedConfigs`, measurability, and zero-measure complement theorems.
-/
public section
noncomputable section
open Bornology Function MeasureTheory Set TopologicalSpace TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section PrivateHelpers
private def ofTuple {S : Type*} [Bornology S] {m : ℕ} (t : Fin m → S) : PointConfig S :=
  ⟨range t, IsLocallyFiniteSet.of_finite (Set.finite_range t)⟩

private def equivRange {S : Type*} {m : ℕ} {t : Fin m → S} (ht : Function.Injective t) :
    Fin m ≃ range t := Equiv.ofBijective (fun i ↦ ⟨t i, ⟨i, rfl⟩⟩)
  ⟨fun _ _ h ↦ ht (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩

private lemma nullSingletonClass_restrict {S : Type*} [MeasurableSpace S] (ν : Measure S)
    [NullSingletonClass ν] (Λ : Set S) : NullSingletonClass (ν.restrict Λ) :=
  ⟨fun x ↦ le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton x).le) bot_le⟩

private lemma tsum_set_congr {S : Type*} {A B : Set S} (h : A = B) (f : S → ℝ≥0∞) :
    (∑' x : A, f x.val) = ∑' x : B, f x.val := by subst h; rfl

private lemma tsum_inter_eq_indicator {S : Type*} (A B : Set S) (f : S → ℝ≥0∞) :
    (∑' x : ↑(A ∩ B), f x.val) = ∑' x : A, B.indicator f x.val := by
  rw [tsum_subtype (A ∩ B) f, tsum_subtype A (B.indicator f)]
  exact tsum_congr fun x ↦ by by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

private lemma tsum_distinctTuples_zero {S : Type*} (A : Set S) (f : distinctTuples 0 A → ℝ≥0∞) :
    (∑' u : distinctTuples 0 A, f u) = f ⟨Fin.elim0, by simp [distinctTuples_zero]⟩ :=
  tsum_eq_single _ fun _ hu ↦ False.elim (hu (Subtype.ext (funext fun i ↦ Fin.elim0 i)))

private lemma measurable_snoc_pair {α S : Type*} [MeasurableSpace α] [MeasurableSpace S] {m : ℕ}
    {u : α → Fin m → S} {v : α → S} (hu : Measurable u) (hv : Measurable v) :
    Measurable fun a : α ↦ Fin.snoc (α := fun _ ↦ S) (u a) (v a) :=
  Measurable.of_eval fun j ↦ by
    rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl
    · convert (measurable_pi_apply i).comp hu using 1; ext a; simp
    · convert hv using 1; ext a; simp

private lemma tsum_pts_eq_tsum_disjointed {S : Type*} [MetricSpace S] (x₀ : S) (f : S → ℝ≥0∞)
    (ω : PointConfig S) : (∑' y : ω.pts, f y.val) = ∑' k : ℕ,
      ∑' y : ↑(ω.pts ∩ disjointed (fun k : ℕ ↦ Metric.closedBall x₀ (k : ℝ)) k), f y.val := by
  let B : ℕ → Set S := fun k ↦ Metric.closedBall x₀ (k : ℝ)
  change _ = ∑' k : ℕ, ∑' y : ↑(ω.pts ∩ disjointed B k), f y.val
  rw [tsum_subtype ω.pts f]; simp_rw [tsum_subtype (ω.pts ∩ disjointed B _) f]; rw [tsum_comm]
  refine tsum_congr fun y ↦ ?_
  have ⟨k, hyk⟩ : ∃ k : ℕ, y ∈ disjointed B k := mem_iUnion.mp <| by
    rw [iUnion_disjointed]; exact mem_iUnion.mpr (exists_nat_ge (dist y x₀))
  rw [tsum_eq_single k fun n hn ↦ indicator_of_notMem
    (fun (h : y ∈ ω.pts ∩ disjointed B n) ↦ (disjoint_disjointed B hn).le_bot ⟨h.2, hyk⟩) _]
  by_cases hyω : y ∈ ω.pts <;> simp [hyω, hyk]

private lemma measurable_tsum_pts_prod (X : Type*) [MeasurableSpace X] {S : Type*} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] {g : X × S → ℝ≥0∞} (hg : Measurable g) :
    Measurable fun p : X × PointConfig S ↦ ∑' y : p.2.pts, g (p.1, y.val) := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne
    simp_rw [fun p : X × PointConfig S ↦ tsum_pts_eq_tsum_disjointed x₀ (fun y ↦ g (p.1, y)) p.2]
    exact Measurable.tsum fun k ↦ measurable_tsum_window_prod
      (Metric.isBounded_closedBall.subset (disjointed_subset _ k))
      (MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k) hg
  · have : IsEmpty S := not_nonempty_iff.mp hne
    convert (measurable_const : Measurable fun _ : X × PointConfig S ↦ (0 : ℝ≥0∞)) using 1
    ext ⟨_, _⟩; exact tsum_empty

private lemma measurable_tsum_erasePt {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω : PointConfig S ↦ ∑' x : ω.pts, F (x.val, ω.erasePt x.val) :=
  (measurable_tsum_pts_prod (PointConfig S) (hF.comp
    (measurable_snd.prodMk (measurable_erasePt_pair.comp measurable_swap)))).comp
    (measurable_id.prodMk measurable_id)

private lemma measurable_tsum_window_erasePt {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] {Λ : Set S} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    Measurable fun ω : PointConfig S ↦ ∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val) :=
  (measurable_tsum_window_prod hΛb hΛm (hF.comp
    (measurable_snd.prodMk (measurable_erasePt_pair.comp measurable_swap)))).comp
    (measurable_id.prodMk measurable_id)

private lemma measurable_tsum_distinctTuples_fin {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) :
    ∀ {k : ℕ} {F : (Fin k → S) × (Fin m → S) × PointConfig S → ℝ≥0∞}, Measurable F →
      Measurable fun p : (Fin k → S) × PointConfig S ↦
        ∑' x : distinctTuples m p.2.pts, F (p.1, x.val, p.2.eraseSet (range x.val)) := by
  induction m with
  | zero =>
    intro k F hF; convert hF.comp (measurable_fst.prodMk
      ((measurable_const (a := Fin.elim0)).prodMk measurable_snd)) using 1
    ext ⟨a, ω⟩; rw [tsum_distinctTuples_zero]; simp [range_eq_empty]
  | succ m ih =>
    intro k F hF
    let F' : (Fin (k + 1) → S) × (Fin m → S) × PointConfig S → ℝ≥0∞ :=
      fun q ↦ F (Fin.init q.1, Fin.snoc (α := fun _ ↦ S) q.2.1 (q.1 (Fin.last k)), q.2.2)
    have hF' : Measurable F' := hF.comp
      ((Measurable.of_eval fun i ↦ (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk
        ((measurable_snoc_pair (measurable_fst.comp measurable_snd)
          ((measurable_pi_apply (Fin.last k)).comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd)))
    let mapG : ((Fin k → S) × PointConfig S) × S → (Fin (k + 1) → S) × PointConfig S :=
      fun q ↦ (Fin.snoc (α := fun _ ↦ S) q.1.1 q.2, q.1.2.erasePt q.2)
    have hmapG : Measurable mapG :=
      (measurable_snoc_pair (u := fun q : ((Fin k → S) × PointConfig S) × S ↦ q.1.1) (v := Prod.snd)
        (measurable_fst.comp measurable_fst) measurable_snd).prodMk
        (measurable_erasePt_pair.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hG_eq : (fun q : ((Fin k → S) × PointConfig S) × S ↦
        ∑' x : distinctTuples m (q.1.2.erasePt q.2).pts,
          F (q.1.1, Fin.snoc (α := fun _ ↦ S) x.val q.2,
            (q.1.2.erasePt q.2).eraseSet (range x.val))) =
        (fun r : (Fin (k + 1) → S) × PointConfig S ↦
          ∑' x : distinctTuples m r.2.pts, F' (r.1, x.val, r.2.eraseSet (range x.val))) ∘ mapG := by
      ext ⟨⟨a, ω⟩, y⟩; refine tsum_congr fun x ↦ ?_
      have h1 : Fin.init (Fin.snoc (α := fun _ ↦ S) a y) = a := by ext i; simp [Fin.init]
      dsimp only [F', mapG, Function.comp_apply]; rw [h1, Fin.snoc_last]
    convert (measurable_tsum_pts_prod ((Fin k → S) × PointConfig S)
      (hG_eq ▸ (ih hF').comp hmapG)).comp (measurable_id.prodMk measurable_snd) using 1
    ext ⟨a, ω⟩; exact tsum_distinctTuples_succ_eq ω (fun z η ↦ F (a, z, η))

private lemma measurable_ofTuple {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S]
    [BorelSpace S] : ∀ m : ℕ, Measurable (ofTuple : (Fin m → S) → PointConfig S)
  | 0 => by
    convert (measurable_const (a := (PointConfig.empty : PointConfig S))) using 1
    ext t x; simp [ofTuple, range_eq_empty]
  | m + 1 => by
    have hinit : Measurable (Fin.init : (Fin (m + 1) → S) → Fin m → S) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc
    convert measurable_insertPt_pair.comp
      ((measurable_pi_apply (Fin.last m)).prodMk ((measurable_ofTuple m).comp hinit)) using 1
    ext u y; have hr : range u = insert (u (Fin.last m)) (range (Fin.init u)) := by
      conv_lhs => rw [← Fin.snoc_init_self u]; exact Fin.range_snoc _ _
    simp [ofTuple, hr]

private lemma measurableSet_distinctTuples {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] (m : ℕ) {Λ : Set S} (hΛ : MeasurableSet Λ) :
    MeasurableSet (distinctTuples m Λ) := by
  have heq : distinctTuples m Λ = (⋂ i : Fin m, ⋂ j : Fin m, {t : Fin m → S | i ≠ j → t i ≠ t j}) ∩
      (⋂ i : Fin m, {t : Fin m → S | t i ∈ Λ}) := by
    ext t; simp only [mem_distinctTuples_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      range_subset_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i j hij h ↦ hij (h1 h), h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun i j h ↦ by_contra fun hij ↦ h1 i j hij h, h2⟩⟩
  rw [heq]; exact (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.imp (.const (i ≠ j))
      (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl).inter
    (MeasurableSet.iInter fun i ↦ measurable_pi_apply i hΛ)

private lemma lintegral_pi_fin_snoc {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (m : ℕ) {h : (Fin (m + 1) → X) → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ w : Fin (m + 1) → X, h w ∂Measure.pi (fun _ ↦ μ) =
      ∫⁻ y : X, ∫⁻ x : Fin m → X, h (Fin.snoc x y) ∂Measure.pi (fun _ ↦ μ) ∂μ := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ X) (Fin.last m)).symm
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) (Fin.last m)).symm
  rw [← hmp.lintegral_comp hh, lintegral_prod (fun p ↦ h (e p)) (hh.comp e.measurable).aemeasurable]
  refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_; congr 1; ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨i, rfl⟩ | rfl <;>
    simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

private lemma pi_zero_eq_dirac {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    Measure.pi (fun _ : Fin 0 ↦ μ) = Measure.dirac Fin.elim0 := by
  simpa [MeasurableEquiv.map_map_symm,
    Measure.map_dirac' (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm.measurable,
    Subsingleton.elim ((MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm ()) Fin.elim0]
    using congrArg (fun M ↦ M.map (MeasurableEquiv.ofUniqueOfUnique (Fin 0 → X) Unit).symm)
      (measurePreserving_pi_empty (fun _ : Fin 0 ↦ μ)).map_eq

private lemma lintegral_pi_mono_measure {X : Type*} [MeasurableSpace X] {μ₁ μ₂ : Measure X}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (hle : μ₁ ≤ μ₂) :
    ∀ (m : ℕ) {g : (Fin m → X) → ℝ≥0∞}, Measurable g →
      ∫⁻ t, g t ∂Measure.pi (fun _ : Fin m ↦ μ₁) ≤ ∫⁻ t, g t ∂Measure.pi (fun _ : Fin m ↦ μ₂)
  | 0, _, _ => by rw [pi_zero_eq_dirac μ₁, pi_zero_eq_dirac μ₂]
  | m + 1, g, hg => by
    rw [lintegral_pi_fin_snoc μ₁ m hg, lintegral_pi_fin_snoc μ₂ m hg]
    exact (lintegral_mono fun _ ↦ lintegral_pi_mono_measure hle m
      (hg.comp (measurable_snoc_pair measurable_id measurable_const))).trans
      (lintegral_mono' hle le_rfl)

private lemma measure_ne_top_of_isBounded {S : Type*} [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] {ν : Measure S} [IsLocallyFiniteMeasure ν] {Λ : Set S}
    (hΛb : IsBounded Λ) : ν Λ ≠ ⊤ := by
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; obtain ⟨r, hr⟩ := hΛb.subset_closedBall x₀
    exact ((measure_mono hr).trans_lt (isCompact_closedBall x₀ r).measure_lt_top).ne
  · have : IsEmpty S := not_nonempty_iff.mp hne
    rw [eq_empty_of_isEmpty Λ, measure_empty]; exact ENNReal.zero_ne_top

private lemma tsum_one_distinctTuples_of_ncard {S : Type*} [Bornology S] :
    ∀ (m : ℕ) {A : Set S}, A.Finite → A.ncard = m →
      (∑' _ : distinctTuples m A, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞)
  | 0, _, _, _ => by rw [tsum_distinctTuples_zero]; simp
  | m + 1, A, hfin, hcard => by
    let ω : PointConfig S := ⟨A, IsLocallyFiniteSet.of_finite hfin⟩
    have hinner (y : ω.pts) :
        (∑' _ : distinctTuples m (ω.erasePt y.val).pts, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞) := by
      rw [show (ω.erasePt y.val).pts = A \ {y.val} from PointConfig.pts_erasePt y.val ω]
      exact tsum_one_distinctTuples_of_ncard m hfin.sdiff
        (by rw [Set.ncard_sdiff_singleton_of_mem y.property, hcard]; simp)
    rw [show (∑' _ : distinctTuples (m + 1) A, (1 : ℝ≥0∞)) =
        ∑' _ : distinctTuples (m + 1) ω.pts, (1 : ℝ≥0∞) from rfl,
      tsum_distinctTuples_succ_eq (m := m) ω (fun _ _ ↦ (1 : ℝ≥0∞))]
    simp_rw [hinner]
    rw [show (∑' _ : ω.pts, (m.factorial : ℝ≥0∞)) = ∑' _ : A, (m.factorial : ℝ≥0∞) * 1 from
        tsum_congr fun _ ↦ (mul_one _).symm,
      ENNReal.tsum_mul_left, ENNReal.tsum_set_one, ← hfin.cast_ncard_eq, hcard,
      ENat.toENNReal_coe, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma range_eq_of_mem_distinctTuples_of_ncard {S : Type*} {m : ℕ} {A : Set S}
    (hfin : A.Finite) (hcard : A.ncard = m) {t : Fin m → S} (ht : t ∈ distinctTuples m A) :
    range t = A := by
  have ht' := mem_distinctTuples_iff.mp ht
  have hrc : (range t).ncard = m := by
    rw [← image_univ, Set.ncard_image_of_injective univ ht'.1, Set.ncard_univ, Nat.card_fin]
  exact Set.eq_of_subset_of_ncard_le ht'.2 (by rw [hcard, hrc]) hfin

private lemma insertionPairEnergy_ofTuple {S : Type*} [Bornology S] (φ : S → S → ℝ≥0∞) {m : ℕ}
    {t : Fin m → S} (ht : Function.Injective t) (x : S) :
    insertionPairEnergy φ x (ofTuple t) = ∑ i : Fin m, φ x (t i) := by
  rw [insertionPairEnergy_def, show (∑' y : (ofTuple t).pts, φ x y.val) = ∑' y : range t, φ x y.val
    from rfl, ← (equivRange ht).tsum_eq, tsum_fintype]; rfl

private lemma measurable_mayerFun_left {S : Type*} [MeasurableSpace S] {φ : S → S → ℝ≥0∞}
    (β : ℝ≥0) {x : S} (hφx : Measurable (φ x)) : Measurable (mayerFun φ β x) := by
  rw [show mayerFun φ β x = fun y ↦ 1 - expNegENNReal ((β : ℝ≥0∞) * φ x y) from
    funext fun y ↦ mayerFun_def φ β x y]
  exact measurable_const.sub (measurable_expNegENNReal.comp (measurable_const.mul hφx))
end PrivateHelpers
/-! ### The Georgii–Nguyen–Zessin (GNZ) equation -/
section GNZDefs
variable {S : Type*} [Bornology S] [MeasurableSpace S]
/-- A probability measure `P` on `PointConfig S` satisfies the Georgii–Nguyen–Zessin (GNZ) equation
for intensity `ν`, pair potential `φ`, activity `z : ℝ≥0`, and inverse temperature `β : ℝ≥0` if
`∫⁻ ω, ∑' x : ω.pts, F (x, ω \ {x}) ∂P = z * ∫⁻ x, ∫⁻ ω, F (x, ω) * exp(-β E(x, ω)) ∂P ∂ν`. -/
def SatisfiesGNZ (ν : Measure S) (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S)) :
    Prop := IsProbabilityMeasure P ∧ ∀ ⦃F : S × PointConfig S → ℝ≥0∞⦄, Measurable F →
  ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂P =
    (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν
section GNZAPI
variable {ν : Measure S} {φ : S → S → ℝ≥0∞} {z β : ℝ≥0} {P : Measure (PointConfig S)}
@[grind =] theorem satisfiesGNZ_iff : SatisfiesGNZ ν φ z β P ↔
    IsProbabilityMeasure P ∧ ∀ ⦃F : S × PointConfig S → ℝ≥0∞⦄, Measurable F →
      ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂P =
        (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν := Iff.rfl

theorem SatisfiesGNZ.isProbabilityMeasure (hP : SatisfiesGNZ ν φ z β P) :
    IsProbabilityMeasure P := hP.1

theorem SatisfiesGNZ.lintegral_tsum_eq (hP : SatisfiesGNZ ν φ z β P)
    {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂P =
      (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν := hP.2 hF

/-- Window-restricted GNZ identity on any measurable set `Λ`. -/
theorem SatisfiesGNZ.lintegral_tsum_window_eq (hP : SatisfiesGNZ ν φ z β P) {Λ : Set S}
    (hΛ : MeasurableSet Λ) {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)) ∂P =
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν := by
  let G : S × PointConfig S → ℝ≥0∞ := (Λ ×ˢ univ).indicator F
  have hlhs (ω : PointConfig S) :
      (∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)) =
        ∑' x : ω.pts, G (x.val, ω.erasePt x.val) := by
    rw [tsum_inter_eq_indicator ω.pts Λ (fun x ↦ F (x, ω.erasePt x))]
    exact tsum_congr fun x ↦ by by_cases hxΛ : x.val ∈ Λ <;> simp [G, hxΛ]
  simp_rw [hlhs]; rw [hP.lintegral_tsum_eq (hF.indicator (hΛ.prod .univ)), ← lintegral_indicator hΛ]
  refine congrArg _ (lintegral_congr fun x ↦ ?_); by_cases hxΛ : x ∈ Λ
  · rw [indicator_of_mem hxΛ]
    exact lintegral_congr fun ω ↦ by rw [indicator_of_mem (mk_mem_prod hxΛ (mem_univ ω))]
  · rw [indicator_of_notMem hxΛ]
    exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [G]; rw [indicator_of_notMem (fun h ↦ hxΛ (mem_prod.mp h).1), zero_mul]; rfl)
end GNZAPI
end GNZDefs
section PoissonBaseGNZ
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
theorem satisfiesGNZ_poissonConfigMeasure_of_zero_beta (ν : Measure S) [IsLocallyFiniteMeasure ν]
    [NullSingletonClass ν] (φ : S → S → ℝ≥0∞) (z : ℝ≥0) :
    SatisfiesGNZ ν φ z 0 (poissonConfigMeasure z ν) := ⟨inferInstance, fun _ hF ↦ by
  simp_rw [insertionBoltzmannFactor_zero_beta, mul_one]
  exact lintegral_tsum_erasePt_poissonConfigMeasure z ν hF⟩

theorem satisfiesGNZ_poissonConfigMeasure_of_zero_potential (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] (z β : ℝ≥0) :
    SatisfiesGNZ ν (fun _ _ ↦ 0) z β (poissonConfigMeasure z ν) := ⟨inferInstance, fun _ hF ↦ by
  simp_rw [insertionBoltzmannFactor_zero_potential, mul_one]
  exact lintegral_tsum_erasePt_poissonConfigMeasure z ν hF⟩
end PoissonBaseGNZ
section DLRToGNZ
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
/-- Under `gibbsSpecMeasure ν φ z β Λ γ` on measurable `Λ`, `ω.window Λ = ω` almost surely. -/
theorem ae_window_eq_self_gibbsSpecMeasure (ν : Measure S) [SigmaFinite ν] (φ : S → S → ℝ≥0∞)
    (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ) (γ : PointConfig S) :
    ∀ᵐ ω ∂gibbsSpecMeasure ν φ z β Λ γ, ω.window Λ = ω := by
  rw [ae_iff, gibbsSpecMeasure_def]
  exact withDensity_absolutelyContinuous _ _ <| (prob_compl_eq_zero_iff
    (measurableSet_eq_fun (measurable_window_of_measurableSet hΛ) measurable_id)).mpr
    (windowPoissonConfigMeasure_window_eq_self z ν hΛ)
variable (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
/-- **Finite-volume GNZ equation for `gibbsSpecMeasure`** (interior points `x ∈ ω.pts`). -/
theorem lintegral_tsum_gibbsSpecMeasure {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ)
    (γ : PointConfig S) {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂gibbsSpecMeasure ν φ z β Λ γ =
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) *
        insertionBoltzmannFactor φ β x (PointConfig.concat Λ ω γ)
        ∂gibbsSpecMeasure ν φ z β Λ γ ∂ν := by
  have : NullSingletonClass (ν.restrict Λ) := nullSingletonClass_restrict ν Λ
  let Z := windowPartitionFun ν φ z β Λ γ; let π := windowPoissonConfigMeasure z ν Λ
  have hw_m : Measurable fun ω ↦ windowBoltzmannWeight φ β Λ ω γ :=
    (measurable_windowBoltzmannWeight hφ_meas β hΛ).of_uncurry_right
  have hbf_m : Measurable fun p : S × PointConfig S ↦
      insertionBoltzmannFactor φ β p.1 (PointConfig.concat Λ p.2 γ) :=
    (measurable_insertionBoltzmannFactor hφ_meas β).comp (measurable_fst.prodMk
      ((measurable_concat_of_measurableSet hΛ).of_uncurry_right.comp measurable_snd))
  have hinner_m (x : S) : Measurable fun ω ↦
      F (x, ω) * insertionBoltzmannFactor φ β x (PointConfig.concat Λ ω γ) :=
    (hF.comp (measurable_const.prodMk measurable_id)).mul
      (hbf_m.comp (measurable_const.prodMk measurable_id))
  have hm_rhs : Measurable fun x : S ↦ ∫⁻ ω, windowBoltzmannWeight φ β Λ ω γ *
      (F (x, ω) * insertionBoltzmannFactor φ β x (PointConfig.concat Λ ω γ)) ∂π :=
    ((hw_m.comp measurable_snd).mul (hF.mul hbf_m)).lintegral_prod_right'
  rw [lintegral_gibbsSpecMeasure ν hφ_meas z β hΛ γ (measurable_tsum_erasePt hF)]
  simp_rw [fun x ↦ lintegral_gibbsSpecMeasure ν hφ_meas z β hΛ γ (hinner_m x)]
  rw [lintegral_const_mul Z⁻¹ hm_rhs, ← mul_assoc, mul_comm (z : ℝ≥0∞) Z⁻¹, mul_assoc]; congr 1
  let G (p : S × PointConfig S) : ℝ≥0∞ := windowBoltzmannWeight φ β Λ (p.2.insertPt p.1) γ * F p
  have hG : Measurable G := (hw_m.comp measurable_insertPt_pair).mul hF
  have hπ_eq : π = poissonConfigMeasure z (ν.restrict Λ) :=
    windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict z ν hΛ
  have hlhs_eq :
      ∫⁻ ω, windowBoltzmannWeight φ β Λ ω γ * (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂π =
        ∫⁻ ω, (∑' x : ω.pts, G (x.val, ω.erasePt x.val))
          ∂poissonConfigMeasure z (ν.restrict Λ) := by
    rw [hπ_eq]; refine lintegral_congr fun ω ↦ ?_; rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun x ↦ by dsimp only [G]; rw [PointConfig.insertPt_erasePt_of_mem x.property]
  rw [hlhs_eq, lintegral_tsum_erasePt_poissonConfigMeasure z (ν.restrict Λ) hG]; congr 1
  refine setLIntegral_congr_fun hΛ fun x hxΛ ↦ ?_; rw [hπ_eq]
  have hae : ∀ᵐ ω ∂poissonConfigMeasure z (ν.restrict Λ), x ∉ ω.pts := by
    rw [ae_iff]; simpa using poissonConfigMeasure_mem_pts z (ν.restrict Λ) x
  refine lintegral_congr_ae (hae.mono fun ω hxω ↦ ?_)
  dsimp only [G]; rw [windowBoltzmannWeight_insertPt hφ β hxΛ hxω γ]; ring

/-- **Concatenated finite-volume GNZ equation** on `Λ` for `gibbsSpecMeasure ν φ z β Λ γ`. -/
theorem lintegral_tsum_concat_gibbsSpecMeasure {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ)
    (γ : PointConfig S) {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ↑((PointConfig.concat Λ ω γ).pts ∩ Λ),
        F (x.val, (PointConfig.concat Λ ω γ).erasePt x.val)) ∂gibbsSpecMeasure ν φ z β Λ γ =
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, PointConfig.concat Λ ω γ) *
        insertionBoltzmannFactor φ β x (PointConfig.concat Λ ω γ)
        ∂gibbsSpecMeasure ν φ z β Λ γ ∂ν := by
  let F' : S × PointConfig S → ℝ≥0∞ := fun p ↦ F (p.1, PointConfig.concat Λ p.2 γ)
  refine (lintegral_congr_ae (g := fun ω ↦ ∑' x : ω.pts, F' (x.val, ω.erasePt x.val)) ?_).trans
    (lintegral_tsum_gibbsSpecMeasure ν hφ hφ_meas z β hΛ γ (hF.comp (measurable_fst.prodMk
      ((measurable_concat_of_measurableSet hΛ).of_uncurry_right.comp measurable_snd))))
  filter_upwards [ae_window_eq_self_gibbsSpecMeasure ν φ z β hΛ γ] with ω hω
  have hpts : (PointConfig.concat Λ ω γ).pts ∩ Λ = ω.pts := by
    rw [← PointConfig.pts_window, PointConfig.window_concat_self, hω]
  have hsub : ω.pts ⊆ Λ := fun x hx ↦ by rw [← hω, PointConfig.pts_window] at hx; exact hx.2
  rw [tsum_subtype _ (fun x ↦ F (x, (PointConfig.concat Λ ω γ).erasePt x)), hpts,
    tsum_subtype ω.pts (fun x ↦ F' (x, ω.erasePt x))]
  refine tsum_congr fun x ↦ ?_; by_cases hx : x ∈ ω.pts
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    have her : (PointConfig.concat Λ ω γ).erasePt x = PointConfig.concat Λ (ω.erasePt x) γ := by
      ext y; simp only [PointConfig.pts_erasePt, PointConfig.pts_concat, Set.mem_sdiff, mem_union,
        mem_inter_iff, mem_compl_iff, mem_singleton_iff]
      by_cases hyx : y = x <;> simp [hyx, hsub hx]
    dsimp only [F']; rw [her]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- For measurable `Λ` with `ν Λ ≠ ⊤`, `gibbsSpecMeasure ν φ z β Λ γ` satisfies `SatisfiesGNZ`
with respect to `(ν.restrict Λ).withDensity (fun x ↦ exp(-β E(x, γ_{Λᶜ})))`. -/
theorem satisfiesGNZ_gibbsSpecMeasure {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ)
    (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) :
    SatisfiesGNZ ((ν.restrict Λ).withDensity fun x ↦ insertionBoltzmannFactor φ β x (γ.window Λᶜ))
      φ z β (gibbsSpecMeasure ν φ z β Λ γ) := by
  refine ⟨isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ, fun F hF ↦ ?_⟩
  have := isProbabilityMeasure_gibbsSpecMeasure ν hφ_meas z β hΛ hνΛ γ
  rw [lintegral_tsum_gibbsSpecMeasure ν hφ hφ_meas z β hΛ γ hF]; congr 1
  let d : S → ℝ≥0∞ := fun x ↦ insertionBoltzmannFactor φ β x (γ.window Λᶜ)
  have hd : Measurable d := (measurable_insertionBoltzmannFactor hφ_meas β).comp
    (measurable_id.prodMk (measurable_const (a := γ.window Λᶜ)))
  have hinner_m : Measurable fun x : S ↦
      ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂gibbsSpecMeasure ν φ z β Λ γ :=
    (hF.mul (measurable_insertionBoltzmannFactor hφ_meas β)).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul (ν.restrict Λ) hd hinner_m]
  refine setLIntegral_congr_fun hΛ fun x _ ↦ ?_
  have hf_x : Measurable fun ω ↦ F (x, ω) * insertionBoltzmannFactor φ β x ω :=
    (hF.comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_insertionBoltzmannFactor hφ_meas β).comp (measurable_const.prodMk measurable_id))
  rw [Pi.mul_apply, ← lintegral_const_mul (d x) hf_x]
  exact lintegral_congr_ae <| (ae_window_eq_self_gibbsSpecMeasure ν φ z β hΛ γ).mono fun ω hω ↦ by
    dsimp only [d]; rw [insertionBoltzmannFactor_concat, hω]; ring

/-- Window-restricted `DLR ⇒ GNZ`: any continuum Gibbs measure satisfies GNZ on every bounded
measurable window `Λ`. -/
theorem IsContinuumGibbsMeasure.lintegral_tsum_window_eq {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {z β : ℝ≥0} {P : Measure (PointConfig S)} (hP : IsContinuumGibbsMeasure ν φ z β P)
    {Λ : Set S} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ↑(ω.pts ∩ Λ), F (x.val, ω.erasePt x.val)) ∂P =
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) * insertionBoltzmannFactor φ β x ω ∂P ∂ν := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  rw [hP.lintegral_eq hΛb hΛm (measurable_tsum_window_erasePt hΛb hΛm hF)]
  simp_rw [fun γ ↦ lintegral_tsum_concat_gibbsSpecMeasure ν hφ hφ_meas z β hΛm γ hF]
  let K (p : S × PointConfig S) : ℝ≥0∞ := ∫⁻ ω, F (p.1, PointConfig.concat Λ ω p.2) *
    insertionBoltzmannFactor φ β p.1 (PointConfig.concat Λ ω p.2) ∂gibbsSpecMeasure ν φ z β Λ p.2
  have hcat : Measurable fun q : PointConfig S × S × PointConfig S ↦
      (q.2.1, PointConfig.concat Λ q.1 q.2.2) :=
    (measurable_fst.comp measurable_snd).prodMk ((measurable_concat_of_measurableSet hΛm).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hK_eq : (fun p : S × PointConfig S ↦
      (windowPartitionFun ν φ z β Λ p.2)⁻¹ * ∫⁻ ω, windowBoltzmannWeight φ β Λ ω p.2 *
        (F (p.1, PointConfig.concat Λ ω p.2) *
          insertionBoltzmannFactor φ β p.1 (PointConfig.concat Λ ω p.2))
        ∂windowPoissonConfigMeasure z ν Λ) = K := funext fun ⟨x, γ⟩ ↦
    (lintegral_gibbsSpecMeasure ν hφ_meas z β hΛm γ (((hF.comp hcat).mul
      ((measurable_insertionBoltzmannFactor hφ_meas β).comp hcat)).comp
        (measurable_id.prodMk (measurable_const (a := (x, γ)))))).symm
  have hK_m : Measurable K := hK_eq ▸ ((measurable_windowPartitionFun ν hφ_meas z β hΛm).comp
    measurable_snd).inv.mul ((((measurable_windowBoltzmannWeight hφ_meas β hΛm).comp
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))).mul
        ((hF.comp hcat).mul
          ((measurable_insertionBoltzmannFactor hφ_meas β).comp hcat))).lintegral_prod_left')
  rw [lintegral_const_mul (z : ℝ≥0∞) hK_m.lintegral_prod_left']; congr 1
  rw [lintegral_lintegral_swap (show AEMeasurable (uncurry fun γ x ↦ K (x, γ))
    (P.prod (ν.restrict Λ)) from (hK_m.comp measurable_swap).aemeasurable)]
  exact setLIntegral_congr_fun hΛm fun x _ ↦
    (hP.lintegral_eq hΛb hΛm ((hF.comp (measurable_const.prodMk measurable_id)).mul
      ((measurable_insertionBoltzmannFactor hφ_meas β).comp
        (measurable_const.prodMk measurable_id)))).symm

/-- **`DLR ⇒ GNZ`**: every continuum Gibbs measure for a symmetric jointly measurable pair
potential `φ` on a proper metric Borel space with locally finite atomless `ν` satisfies
`SatisfiesGNZ`. -/
theorem IsContinuumGibbsMeasure.satisfiesGNZ {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
    {z β : ℝ≥0} {P : Measure (PointConfig S)} (hP : IsContinuumGibbsMeasure ν φ z β P) :
    SatisfiesGNZ ν φ z β P := by
  refine ⟨hP.isProbabilityMeasure, fun F hF ↦ ?_⟩
  by_cases hne : Nonempty S
  · obtain ⟨x₀⟩ := hne; let A : ℕ → Set S := disjointed fun k ↦ Metric.closedBall x₀ (k : ℝ)
    have hAm (k : ℕ) : MeasurableSet (A k) :=
      MeasurableSet.disjointed (fun _ ↦ measurableSet_closedBall) k
    have hAb (k : ℕ) : IsBounded (A k) :=
      Metric.isBounded_closedBall.subset (disjointed_subset _ k)
    have hAu : (⋃ k : ℕ, A k) = univ := by rw [iUnion_disjointed]; ext x; simp
    simp_rw [fun ω ↦ tsum_pts_eq_tsum_disjointed x₀ (fun x ↦ F (x, ω.erasePt x)) ω]
    rw [lintegral_tsum fun k ↦ (measurable_tsum_window_erasePt (hAb k) (hAm k) hF).aemeasurable,
      tsum_congr fun k ↦ hP.lintegral_tsum_window_eq ν hφ hφ_meas (hAb k) (hAm k) hF,
      ENNReal.tsum_mul_left, ← lintegral_iUnion hAm (disjoint_disjointed _), hAu,
      Measure.restrict_univ]
  · have : IsEmpty S := not_nonempty_iff.mp hne
    simp_rw [tsum_empty]; rw [lintegral_zero, lintegral_of_isEmpty, mul_zero]
end DLRToGNZ
/-! ### Tuple internal energy, multivariate GNZ, and `GNZ ⇒ DLR` -/
section TupleInternalEnergy
variable {S : Type*}
/-- Internal pair interaction energy `∑_{i < j} φ(t_i, t_j)` of an ordered `m`-tuple `t`. -/
def tupleInternalEnergy (φ : S → S → ℝ≥0∞) {m : ℕ} (t : Fin m → S) : ℝ≥0∞ :=
  ∑ i : Fin m, ∑ j : Fin m, if i < j then φ (t i) (t j) else 0

theorem tupleInternalEnergy_def (φ : S → S → ℝ≥0∞) {m : ℕ} (t : Fin m → S) :
    tupleInternalEnergy φ t = ∑ i : Fin m, ∑ j : Fin m, if i < j then φ (t i) (t j) else 0 := (rfl)

@[simp, grind =] theorem tupleInternalEnergy_zero (φ : S → S → ℝ≥0∞) (t : Fin 0 → S) :
    tupleInternalEnergy φ t = 0 := by simp [tupleInternalEnergy_def]

@[simp, grind =] theorem tupleInternalEnergy_one (φ : S → S → ℝ≥0∞) (t : Fin 1 → S) :
    tupleInternalEnergy φ t = 0 := by simp [tupleInternalEnergy_def]

theorem tupleInternalEnergy_two (φ : S → S → ℝ≥0∞) (t : Fin 2 → S) :
    tupleInternalEnergy φ t = φ (t 0) (t 1) := by simp [tupleInternalEnergy_def, Fin.sum_univ_two]

@[simp, grind =] theorem tupleInternalEnergy_zero_potential {m : ℕ} (t : Fin m → S) :
    tupleInternalEnergy (fun _ _ : S ↦ (0 : ℝ≥0∞)) t = 0 := by simp [tupleInternalEnergy_def]

/-- Recursion under `Fin.snoc`: `E(t_0, …, t_{m-1}, y) = E(t) + ∑ i, φ(t_i, y)`. -/
theorem tupleInternalEnergy_snoc (φ : S → S → ℝ≥0∞) {m : ℕ} (t : Fin m → S) (y : S) :
    tupleInternalEnergy φ (Fin.snoc t y) = tupleInternalEnergy φ t + ∑ i : Fin m, φ (t i) y := by
  simp only [tupleInternalEnergy_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hlast : (∑ j : Fin m, if Fin.last m < j.castSucc then φ y (t j) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
      False.elim (not_lt.mpr (Fin.castSucc_lt_last j).le h)
  rw [hlast, show (if Fin.last m < Fin.last m then φ y y else 0) = 0 by simp, zero_add, add_zero,
    Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp [Fin.castSucc_lt_castSucc_iff]) (Finset.sum_congr rfl fun i _ ↦ by
    simp [Fin.castSucc_lt_last i])

/-- For symmetric `φ`, `tupleInternalEnergy φ t` equals half the off-diagonal double sum. -/
theorem tupleInternalEnergy_eq_inv_two_mul {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    {m : ℕ} (t : Fin m → S) : tupleInternalEnergy φ t =
      (2 : ℝ≥0∞)⁻¹ * ∑ i : Fin m, ∑ j : Fin m, if i ≠ j then φ (t i) (t j) else 0 := by
  have hsplit (i j : Fin m) : (if i ≠ j then φ (t i) (t j) else 0) =
      (if i < j then φ (t i) (t j) else 0) + (if j < i then φ (t i) (t j) else 0) := by
    rcases lt_trichotomy i j with h | rfl | h <;> simp [*, ne_of_lt, ne_of_gt, not_lt_of_gt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, if j < i then φ (t i) (t j) else 0) =
      tupleInternalEnergy φ t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
      by_cases h : j < i <;> simp [h, hφ.symm (t i) (t j)]
  rw [hswap, ← tupleInternalEnergy_def, ← two_mul, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem measurable_tupleInternalEnergy [MeasurableSpace S] {φ : S → S → ℝ≥0∞}
    (hφ : Measurable (Function.uncurry φ)) (m : ℕ) :
    Measurable fun t : Fin m → S ↦ tupleInternalEnergy φ t := by
  unfold tupleInternalEnergy
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  by_cases hij : i < j
  · simp only [hij, ↓reduceIte]; exact hφ.comp (show Measurable fun t : Fin m → S ↦ (t i, t j) from
      (measurable_pi_apply i).prodMk (measurable_pi_apply j))
  · simp only [hij, ↓reduceIte]; exact measurable_const

private lemma internalPairEnergy_ofTuple [Bornology S] {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) {m : ℕ} {Λ : Set S} {t : Fin m → S}
    (ht : t ∈ distinctTuples m Λ) :
    internalPairEnergy φ Λ (ofTuple t) = tupleInternalEnergy φ t := by
  have ht' := mem_distinctTuples_iff.mp ht
  rw [internalPairEnergy_def, tupleInternalEnergy_eq_inv_two_mul hφ t]; congr 1
  have hr : (ofTuple t).pts ∩ Λ = range t := inter_eq_left.mpr ht'.2
  rw [show (∑' p : distinctTuples 2 ((ofTuple t).pts ∩ Λ), φ (p.val 0) (p.val 1)) =
      ∑' p : distinctTuples 2 (range t), φ (p.val 0) (p.val 1) by rw [hr]]
  let e₀ := equivRange ht'.1; let D : Set (Fin m × Fin m) := {q | q.1 ≠ q.2}
  have hinj (q : D) : Function.Injective ![t q.val.1, t q.val.2] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (q.property (ht'.1 (by simpa using hab)))
    · exact False.elim (q.property (ht'.1 (by simpa using hab.symm)))
    · rfl
  let e : D ≃ distinctTuples 2 (range t) :=
    { toFun := fun q ↦ ⟨![t q.val.1, t q.val.2], mem_distinctTuples_iff.mpr
        ⟨hinj q, by rintro _ ⟨a, rfl⟩; fin_cases a <;> exact ⟨_, rfl⟩⟩⟩
      invFun := fun p ↦ let hp := mem_distinctTuples_iff.mp p.property
        ⟨(e₀.symm ⟨p.val 0, hp.2 ⟨0, rfl⟩⟩, e₀.symm ⟨p.val 1, hp.2 ⟨1, rfl⟩⟩), fun h ↦
          absurd (hp.1 (by simpa [Equiv.apply_symm_apply] using congrArg (fun u ↦ (e₀ u).val) h))
            (by decide)⟩
      left_inv := fun q ↦ Subtype.ext (Prod.ext (e₀.symm_apply_apply _) (e₀.symm_apply_apply _))
      right_inv := fun p ↦ Subtype.ext <| funext fun a ↦ by
        fin_cases a <;> exact congrArg Subtype.val (e₀.apply_symm_apply _) }
  rw [← e.tsum_eq]; change (∑' q : D, φ (t q.val.1) (t q.val.2)) = _
  rw [tsum_subtype D (fun q : Fin m × Fin m ↦ φ (t q.1) (t q.2)), tsum_fintype,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    by_cases h : i = j <;> simp [D, h]

private lemma boundaryPairEnergy_ofTuple [Bornology S] (φ : S → S → ℝ≥0∞) {m : ℕ} {Λ : Set S}
    {t : Fin m → S} (ht : t ∈ distinctTuples m Λ) {γ : PointConfig S} (hγ : γ.pts ∩ Λ = ∅) :
    boundaryPairEnergy φ Λ (ofTuple t) γ = ∑ i : Fin m, insertionPairEnergy φ (t i) γ := by
  have ht' := mem_distinctTuples_iff.mp ht
  have hr : (ofTuple t).pts ∩ Λ = range t := inter_eq_left.mpr ht'.2
  have hγc : γ.pts ∩ Λᶜ = γ.pts := inter_eq_left.mpr fun x hx hxΛ ↦
    (eq_empty_iff_forall_notMem.mp hγ x) ⟨hx, hxΛ⟩
  rw [boundaryPairEnergy_def, show (∑' x : ↑((ofTuple t).pts ∩ Λ),
      ∑' y : ↑(γ.pts ∩ Λᶜ), φ x.val y.val) =
      ∑' x : range t, ∑' y : γ.pts, φ x.val y.val by rw [hr, hγc],
    ← (equivRange ht'.1).tsum_eq, tsum_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ (insertionPairEnergy_def φ (t i) γ).symm

private lemma windowBoltzmannWeight_ofTuple [Bornology S] {φ : S → S → ℝ≥0∞}
    (hφ : IsSymmetricPairPotential φ) (β : ℝ≥0) {m : ℕ} {Λ : Set S} {t : Fin m → S}
    (ht : t ∈ distinctTuples m Λ) {γ : PointConfig S} (hγ : γ.pts ∩ Λ = ∅) :
    windowBoltzmannWeight φ β Λ (ofTuple t) γ = expNegENNReal
      ((β : ℝ≥0∞) * (tupleInternalEnergy φ t + ∑ i : Fin m, insertionPairEnergy φ (t i) γ)) := by
  rw [windowBoltzmannWeight_def, windowPairHamiltonian_def,
    internalPairEnergy_ofTuple hφ ht, boundaryPairEnergy_ofTuple φ ht hγ]
end TupleInternalEnergy
section NcardHelpers
variable {S : Type*} [Bornology S]
private lemma tsum_distinctTuples_ncard_indicator {Λ : Set S} (hΛb : IsBounded Λ) (m : ℕ)
    (G : PointConfig S → ℝ≥0∞) (ω : PointConfig S) :
    (∑' t : distinctTuples m ω.pts,
        ((m.factorial : ℝ≥0∞)⁻¹ * (distinctTuples m Λ).indicator 1 t.val *
          {γ : PointConfig S | γ.pts ∩ Λ = ∅}.indicator 1 (ω.eraseSet (range t.val)) *
          G (PointConfig.concat Λ (ofTuple t.val) (ω.eraseSet (range t.val))))) =
      {η : PointConfig S | (η.pts ∩ Λ).ncard = m}.indicator G ω := by
  let E : Set (PointConfig S) := {γ : PointConfig S | γ.pts ∩ Λ = ∅}
  have hfin : (ω.pts ∩ Λ).Finite := ω.finite_inter hΛb
  by_cases hcard : (ω.pts ∩ Λ).ncard = m
  · rw [indicator_of_mem (show ω ∈ {η : PointConfig S | (η.pts ∩ Λ).ncard = m} from hcard)]
    let D_Λ : Set (Fin m → S) := distinctTuples m (ω.pts ∩ Λ)
    rw [tsum_subtype (distinctTuples m ω.pts)
      (fun t ↦ (m.factorial : ℝ≥0∞)⁻¹ * (distinctTuples m Λ).indicator 1 t *
        E.indicator 1 (ω.eraseSet (range t)) *
        G (PointConfig.concat Λ (ofTuple t) (ω.eraseSet (range t))))]
    have hterm (t : Fin m → S) :
        (distinctTuples m ω.pts).indicator
          (fun t ↦ (m.factorial : ℝ≥0∞)⁻¹ * (distinctTuples m Λ).indicator 1 t *
            E.indicator 1 (ω.eraseSet (range t)) *
            G (PointConfig.concat Λ (ofTuple t) (ω.eraseSet (range t)))) t =
        D_Λ.indicator (fun _ ↦ (m.factorial : ℝ≥0∞)⁻¹ * G ω) t := by
      by_cases ht : t ∈ D_Λ
      · have ht' := mem_distinctTuples_iff.mp ht
        have hreq : range t = ω.pts ∩ Λ := range_eq_of_mem_distinctTuples_of_ncard hfin hcard ht
        have her_mem : ω.eraseSet (range t) ∈ E := by
          change (ω.eraseSet (range t)).pts ∩ Λ = ∅; rw [PointConfig.pts_eraseSet, hreq]; ext; simp
        have hcat : PointConfig.concat Λ (ofTuple t) (ω.eraseSet (range t)) = ω := by
          ext x; simp only [PointConfig.pts_concat, ofTuple, PointConfig.pts_eraseSet, hreq,
            mem_union, mem_inter_iff, mem_sdiff, mem_compl_iff]
          by_cases hxΛ : x ∈ Λ <;> simp [hxΛ]
        rw [indicator_of_mem (distinctTuples_mono m inter_subset_left ht), indicator_of_mem ht,
          indicator_of_mem (mem_distinctTuples_iff.mpr ⟨ht'.1, ht'.2.trans inter_subset_right⟩),
          indicator_of_mem her_mem, hcat, Pi.one_apply, Pi.one_apply, mul_one, mul_one]
      · rw [indicator_of_notMem ht]; by_cases htw : t ∈ distinctTuples m ω.pts
        · have htl : t ∉ distinctTuples m Λ := fun h ↦ ht <| mem_distinctTuples_iff.mpr
            ⟨(mem_distinctTuples_iff.mp htw).1,
              subset_inter (mem_distinctTuples_iff.mp htw).2 (mem_distinctTuples_iff.mp h).2⟩
          rw [indicator_of_mem htw, indicator_of_notMem htl, mul_zero, zero_mul, zero_mul]
        · rw [indicator_of_notMem htw]
    simp_rw [hterm]
    rw [← tsum_subtype D_Λ (fun _ ↦ (m.factorial : ℝ≥0∞)⁻¹ * G ω),
      ← mul_one ((m.factorial : ℝ≥0∞)⁻¹ * G ω), ENNReal.tsum_mul_left,
      show (∑' _ : D_Λ, (1 : ℝ≥0∞)) = (m.factorial : ℝ≥0∞) from
        tsum_one_distinctTuples_of_ncard m hfin hcard,
      mul_comm ((m.factorial : ℝ≥0∞)⁻¹ * G ω), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
        (ENNReal.natCast_ne_top _), one_mul]
  · rw [indicator_of_notMem (show ω ∉ {η : PointConfig S | (η.pts ∩ Λ).ncard = m} from hcard)]
    refine tsum_eq_zero_iff.mpr fun t ↦ ?_
    by_cases htl : t.val ∈ distinctTuples m Λ
    · by_cases her : ω.eraseSet (range t.val) ∈ E
      · exfalso; apply hcard
        have ht' := mem_distinctTuples_iff.mp t.property; have htl' := mem_distinctTuples_iff.mp htl
        have her' : (ω.pts \ range t.val) ∩ Λ = ∅ := by
          simpa [E, PointConfig.pts_eraseSet] using her
        have hsub2 : ω.pts ∩ Λ ⊆ range t.val := fun x ⟨hxω, hxΛ⟩ ↦ by_contra fun hxr ↦
          (eq_empty_iff_forall_notMem.mp her' x) ⟨⟨hxω, hxr⟩, hxΛ⟩
        rw [← Subset.antisymm (subset_inter ht'.2 htl'.2) hsub2, ← image_univ,
          Set.ncard_image_of_injective univ ht'.1, Set.ncard_univ, Nat.card_fin]
      · simp [E, her]
    · simp [htl]

private lemma tsum_distinctTuples_ncard_indicator_window {Λ : Set S} (hΛb : IsBounded Λ) (m : ℕ)
    {G : PointConfig S → ℝ≥0∞} (hG_win : ∀ ω, G (ω.window Λ) = G ω) (ω : PointConfig S) :
    (∑' t : distinctTuples m ω.pts,
        ((m.factorial : ℝ≥0∞)⁻¹ * (distinctTuples m Λ).indicator 1 t.val *
          {η : PointConfig S | η.pts ∩ Λ = ∅}.indicator 1 (ω.eraseSet (range t.val)) *
          G (ofTuple t.val))) =
      {η : PointConfig S | (η.pts ∩ Λ).ncard = m}.indicator G ω := by
  rw [← tsum_distinctTuples_ncard_indicator hΛb m G ω]; refine tsum_congr fun t ↦ ?_
  by_cases htl : t.val ∈ distinctTuples m Λ
  · by_cases her : ω.eraseSet (range t.val) ∈ {η : PointConfig S | η.pts ∩ Λ = ∅}
    · congr 1; rw [← hG_win (ofTuple t.val), ← hG_win (PointConfig.concat Λ (ofTuple t.val) _),
        PointConfig.window_concat_self]
    · simp [her]
  · simp [htl]
end NcardHelpers
section MultivariateGNZAndDLR
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
omit [ProperSpace S] in
private lemma measurable_tupleBoltzmann {φ : S → S → ℝ≥0∞}
    (hφ_meas : Measurable (Function.uncurry φ)) (β : ℝ≥0) (m : ℕ) :
    Measurable fun p : (Fin m → S) × PointConfig S ↦ expNegENNReal ((β : ℝ≥0∞) *
      (tupleInternalEnergy φ p.1 + ∑ i : Fin m, insertionPairEnergy φ (p.1 i) p.2)) :=
  measurable_expNegENNReal.comp (measurable_const.mul
    (((measurable_tupleInternalEnergy hφ_meas m).comp measurable_fst).add
      (Finset.measurable_sum _ fun i _ ↦ (measurable_insertionPairEnergy hφ_meas).comp
        (show Measurable fun p : (Fin m → S) × PointConfig S ↦ (p.1 i, p.2) from
          ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd))))

/-- **`m`-variate GNZ equation**: iterating univariate GNZ via `distinctTuples` peeling. -/
theorem SatisfiesGNZ.lintegral_tsum_distinctTuples_eq {ν : Measure S} [SigmaFinite ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : SatisfiesGNZ ν φ z β P) (m : ℕ) :
    ∀ {F : (Fin m → S) × PointConfig S → ℝ≥0∞}, Measurable F →
      ∫⁻ ω, (∑' t : distinctTuples m ω.pts, F (t.val, ω.eraseSet (range t.val))) ∂P =
        (z : ℝ≥0∞) ^ m * ∫⁻ t : Fin m → S, ∫⁻ ω, F (t, ω) * expNegENNReal ((β : ℝ≥0∞) *
          (tupleInternalEnergy φ t + ∑ i : Fin m, insertionPairEnergy φ (t i) ω))
          ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  induction m with
  | zero =>
    intro F hF; simp_rw [fun ω : PointConfig S ↦
      tsum_distinctTuples_zero ω.pts (fun t ↦ F (t.val, ω.eraseSet (range t.val))),
      range_eq_empty, PointConfig.eraseSet_empty_set, tupleInternalEnergy_zero,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, mul_zero, expNegENNReal_zero, mul_one]
    rw [pow_zero, one_mul, pi_zero_eq_dirac ν, lintegral_dirac' Fin.elim0 hF.lintegral_prod_right']
  | succ m ih =>
    intro F hF; let G : S × PointConfig S → ℝ≥0∞ := fun p ↦ ∑' x : distinctTuples m p.2.pts,
      F (Fin.snoc (α := fun _ ↦ S) x.val p.1, p.2.eraseSet (range x.val))
    have hG_m : Measurable G := (measurable_tsum_distinctTuples_fin m (k := 1)
      (hF.comp ((measurable_snoc_pair (measurable_fst.comp measurable_snd)
        ((measurable_pi_apply 0).comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_snd)))).comp
      ((Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd)
    simp_rw [fun ω ↦ tsum_distinctTuples_succ_eq ω (fun w η ↦ F (w, η))]
    change ∫⁻ ω, (∑' y : ω.pts, G (y.val, ω.erasePt y.val)) ∂P = _
    rw [hP.lintegral_tsum_eq hG_m]
    have hinner (y : S) : ∫⁻ η, G (y, η) * insertionBoltzmannFactor φ β y η ∂P =
        (z : ℝ≥0∞) ^ m * ∫⁻ x : Fin m → S, ∫⁻ ω, F (Fin.snoc (α := fun _ ↦ S) x y, ω) *
          expNegENNReal ((β : ℝ≥0∞) * (tupleInternalEnergy φ (Fin.snoc (α := fun _ ↦ S) x y) +
            ∑ j : Fin (m + 1), insertionPairEnergy φ (Fin.snoc (α := fun _ ↦ S) x y j) ω))
          ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) := by
      let H_y : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun q ↦
        F (Fin.snoc (α := fun _ ↦ S) q.1 y, q.2) *
          expNegENNReal ((β : ℝ≥0∞) * ∑ i : Fin m, φ (q.1 i) y) * insertionBoltzmannFactor φ β y q.2
      have hH_m : Measurable H_y :=
        ((hF.comp ((measurable_snoc_pair measurable_fst measurable_const).prodMk
            measurable_snd)).mul (measurable_expNegENNReal.comp (measurable_const.mul
            (Finset.measurable_sum _ fun i _ ↦ hφ_meas.comp
              (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_const))))).mul
          ((measurable_insertionBoltzmannFactor hφ_meas β).comp
            (measurable_const.prodMk measurable_snd))
      have hsplit : ∫⁻ η, G (y, η) * insertionBoltzmannFactor φ β y η ∂P =
          ∫⁻ η, (∑' x : distinctTuples m η.pts, H_y (x.val, η.eraseSet (range x.val))) ∂P := by
        refine lintegral_congr fun η ↦ ?_; dsimp only [G]; rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun x ↦ ?_; have hx' := mem_distinctTuples_iff.mp x.property
        have hdisj : Disjoint (η.eraseSet (range x.val)).pts (ofTuple x.val).pts := by
          rw [PointConfig.pts_eraseSet]; exact disjoint_sdiff_left
        have hunion : (η.eraseSet (range x.val)).union (ofTuple x.val) = η := by
          ext u; simp only [PointConfig.pts_union, PointConfig.pts_eraseSet, ofTuple,
            mem_union, mem_sdiff]
          exact ⟨fun h ↦ h.elim And.left fun hx ↦ hx'.2 hx,
            fun hu ↦ (Classical.em (u ∈ range x.val)).elim Or.inr fun hx ↦ Or.inl ⟨hu, hx⟩⟩
        have hbf : insertionBoltzmannFactor φ β y η =
            expNegENNReal ((β : ℝ≥0∞) * ∑ i : Fin m, φ (x.val i) y) *
              insertionBoltzmannFactor φ β y (η.eraseSet (range x.val)) := by
          conv_lhs => rw [← hunion]
          rw [insertionBoltzmannFactor_def, insertionPairEnergy_union_disjoint φ y hdisj,
            insertionPairEnergy_ofTuple φ hx'.1 y,
            show (∑ i : Fin m, φ y (x.val i)) = ∑ i : Fin m, φ (x.val i) y from
              Finset.sum_congr rfl fun i _ ↦ hφ.symm y (x.val i),
            mul_add, expNegENNReal_add, mul_comm, insertionBoltzmannFactor_def]
        dsimp only [H_y]; rw [hbf, mul_assoc]
      rw [hsplit, ih hH_m]; congr 1
      refine lintegral_congr fun x ↦ lintegral_congr fun ω ↦ ?_; dsimp only [H_y]
      rw [insertionBoltzmannFactor_def, tupleInternalEnergy_snoc, Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [mul_assoc, mul_assoc, ← expNegENNReal_add, ← expNegENNReal_add, ← mul_add, ← mul_add]
      congr 2; congr 1; ac_rfl
    simp_rw [hinner]
    have hI_m : Measurable fun t : Fin (m + 1) → S ↦ ∫⁻ ω, F (t, ω) * expNegENNReal ((β : ℝ≥0∞) *
        (tupleInternalEnergy φ t + ∑ j : Fin (m + 1), insertionPairEnergy φ (t j) ω)) ∂P :=
      (hF.mul (measurable_tupleBoltzmann hφ_meas β (m + 1))).lintegral_prod_right'
    have hy_m : Measurable fun y : S ↦ ∫⁻ x : Fin m → S, ∫⁻ ω,
        F (Fin.snoc (α := fun _ ↦ S) x y, ω) *
          expNegENNReal ((β : ℝ≥0∞) * (tupleInternalEnergy φ (Fin.snoc (α := fun _ ↦ S) x y) +
            ∑ j : Fin (m + 1), insertionPairEnergy φ (Fin.snoc (α := fun _ ↦ S) x y j) ω))
          ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) :=
      (hI_m.comp (measurable_snoc_pair measurable_snd measurable_fst)).lintegral_prod_right'
    rw [lintegral_const_mul _ hy_m, ← mul_assoc, ← pow_succ', lintegral_pi_fin_snoc ν m hI_m]

private lemma measurable_tupleTest {Λ : Set S} (hΛm : MeasurableSet Λ) {E : Set (PointConfig S)}
    (hEm : MeasurableSet E) (m : ℕ) {G : PointConfig S → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : (Fin m → S) × PointConfig S ↦
      (m.factorial : ℝ≥0∞)⁻¹ * (distinctTuples m Λ).indicator 1 p.1 * E.indicator 1 p.2 *
        G (ofTuple p.1) :=
  (((measurable_const.mul ((measurable_one.indicator (measurableSet_distinctTuples m hΛm)).comp
    measurable_fst)).mul ((measurable_one.indicator hEm).comp measurable_snd)).mul
    (hG.comp ((measurable_ofTuple m).comp measurable_fst)))
section SymmJointMeas
variable {ν : Measure S} [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] {φ : S → S → ℝ≥0∞}
  (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
  {z β : ℝ≥0} {P : Measure (PointConfig S)}
include hφ hφ_meas
/-- **Georgii–Nguyen–Zessin disintegration identity** on any bounded measurable window `Λ`. -/
theorem SatisfiesGNZ.lintegral_eq_windowPoisson_boltzmann (hP : SatisfiesGNZ ν φ z β P)
    {Λ : Set S} (hΛb : IsBounded Λ) (hΛm : MeasurableSet Λ)
    {G : PointConfig S → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G ω ∂P =
      ∫⁻ γ, {η : PointConfig S | η.pts ∩ Λ = ∅}.indicator (1 : PointConfig S → ℝ≥0∞) γ *
        ((expNegENNReal ((z : ℝ≥0∞) * ν Λ))⁻¹ *
          ∫⁻ ω, G (PointConfig.concat Λ ω γ) * windowBoltzmannWeight φ β Λ ω γ
            ∂windowPoissonConfigMeasure z ν Λ) ∂P := by
  have := hP.isProbabilityMeasure; have := nullSingletonClass_restrict ν Λ
  let c := expNegENNReal ((z : ℝ≥0∞) * ν Λ); let E : Set (PointConfig S) := {η | η.pts ∩ Λ = ∅}
  have hc0 : c ≠ 0 := (expNegENNReal_pos_iff.mpr
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top_of_isBounded hΛb))).ne'
  have hEm : MeasurableSet E := measurableSet_pts_inter_eq_empty hΛm
  let π := windowPoissonConfigMeasure z ν Λ; let μΛ := ν.restrict Λ
  have hπ_eq : π = poissonConfigMeasure z μΛ :=
    windowPoissonConfigMeasure_eq_poissonConfigMeasure_restrict z ν hΛm
  have hπE : ∫⁻ η, E.indicator (1 : PointConfig S → ℝ≥0∞) η ∂π = c := by
    rw [lintegral_indicator_one hEm, hπ_eq, poissonConfigMeasure_inter_eq_empty z μΛ hΛm,
      Measure.restrict_apply_self]; exact (expNegENNReal_def _).symm
  let N (m : ℕ) : Set (PointConfig S) := {η | (η.pts ∩ Λ).ncard = m}
  have hncard_m (m : ℕ) : MeasurableSet (N m) :=
    measurableSet_eq_fun (measurable_ncard_inter_of_isBounded hΛb hΛm) measurable_const
  have hstep (m : ℕ) : ∫⁻ ω, (N m).indicator G ω ∂P =
      ∫⁻ γ, E.indicator (1 : PointConfig S → ℝ≥0∞) γ * (c⁻¹ * ∫⁻ ω in N m,
        G (PointConfig.concat Λ ω γ) * windowBoltzmannWeight φ β Λ ω γ ∂π) ∂P := by
    let F_m : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun p ↦ (m.factorial : ℝ≥0∞)⁻¹ *
      (distinctTuples m Λ).indicator 1 p.1 * E.indicator 1 p.2 *
      G (PointConfig.concat Λ (ofTuple p.1) p.2)
    have hFm : Measurable F_m := (((measurable_const.mul ((measurable_one.indicator
      (measurableSet_distinctTuples m hΛm)).comp measurable_fst)).mul ((measurable_one.indicator
        hEm).comp measurable_snd)).mul (hG.comp ((measurable_concat_of_measurableSet hΛm).comp
          (((measurable_ofTuple m).comp measurable_fst).prodMk measurable_snd))))
    let B_m : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun p ↦ F_m p * expNegENNReal ((β : ℝ≥0∞) *
      (tupleInternalEnergy φ p.1 + ∑ i : Fin m, insertionPairEnergy φ (p.1 i) p.2))
    have hBm : Measurable B_m := hFm.mul (measurable_tupleBoltzmann hφ_meas β m)
    have hpi_ind : ∫⁻ t : Fin m → S, ∫⁻ γ, B_m (t, γ) ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) =
        ∫⁻ t : Fin m → S, ∫⁻ γ, B_m (t, γ) ∂P ∂Measure.pi (fun _ : Fin m ↦ μΛ) := by
      rw [← Measure.restrict_pi_pi, ← lintegral_indicator (MeasurableSet.univ_pi fun _ ↦ hΛm)]
      refine lintegral_congr fun t ↦ ?_; by_cases ht : t ∈ Set.univ.pi fun _ : Fin m ↦ Λ
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht]
        exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall fun _ ↦ by
          simp [B_m, F_m, show t ∉ distinctTuples m Λ from
            fun h ↦ ht fun i _ ↦ (mem_distinctTuples_iff.mp h).2 ⟨i, rfl⟩])
    rw [show ∫⁻ ω, (N m).indicator G ω ∂P =
          (z : ℝ≥0∞) ^ m * ∫⁻ t : Fin m → S, ∫⁻ γ, B_m (t, γ) ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) by
        rw [← hP.lintegral_tsum_distinctTuples_eq hφ hφ_meas m hFm]
        exact lintegral_congr fun ω ↦ (tsum_distinctTuples_ncard_indicator hΛb m G ω).symm,
      hpi_ind, lintegral_lintegral_swap hBm.aemeasurable,
      ← lintegral_const_mul _ hBm.lintegral_prod_left']
    refine lintegral_congr fun γ ↦ ?_; rw [← lintegral_indicator (hncard_m m)]
    by_cases hγ : γ ∈ E
    · rw [indicator_of_mem hγ, Pi.one_apply, one_mul]
      let G_γ (ω : PointConfig S) := G (PointConfig.concat Λ ω γ) * windowBoltzmannWeight φ β Λ ω γ
      let K_m : (Fin m → S) × PointConfig S → ℝ≥0∞ := fun p ↦ (m.factorial : ℝ≥0∞)⁻¹ *
        (distinctTuples m Λ).indicator 1 p.1 * E.indicator 1 p.2 * G_γ (ofTuple p.1)
      have hKm : Measurable K_m := measurable_tupleTest hΛm hEm m ((hG.comp
        (measurable_concat_of_measurableSet hΛm).of_uncurry_right).mul
        (measurable_windowBoltzmannWeight hφ_meas β hΛm).of_uncurry_right)
      have hpois := lintegral_tsum_distinctTuples_poissonConfigMeasure z μΛ m hKm
      rw [← hπ_eq] at hpois
      have hfac (t : Fin m → S) : ∫⁻ η, K_m (t, η) ∂π = c * B_m (t, γ) := by
        rw [show (fun η ↦ K_m (t, η)) = fun η ↦ ((m.factorial : ℝ≥0∞)⁻¹ *
            (distinctTuples m Λ).indicator 1 t * G_γ (ofTuple t)) * E.indicator 1 η from
              funext fun η ↦ by dsimp only [K_m]; ring,
          lintegral_const_mul _ (measurable_one.indicator hEm), hπE, mul_comm _ c]
        congr 1; by_cases ht : t ∈ distinctTuples m Λ
        · dsimp only [B_m, F_m, G_γ]
          rw [indicator_of_mem ht, indicator_of_mem hγ, Pi.one_apply, Pi.one_apply, mul_one,
            mul_one, windowBoltzmannWeight_ofTuple hφ β ht (show γ.pts ∩ Λ = ∅ from hγ)]; ring
        · simp [B_m, F_m, ht]
      rw [lintegral_congr (f := fun ω ↦ ∑' t : distinctTuples m ω.pts,
            K_m (t.val, ω.eraseSet (range t.val))) fun ω ↦
            tsum_distinctTuples_ncard_indicator_window hΛb m (fun _ ↦ by dsimp only [G_γ]; simp) ω,
        show (∫⁻ t : Fin m → S, ∫⁻ η, K_m (t, η) ∂π ∂Measure.pi (fun _ : Fin m ↦ μΛ))
          = c * ∫⁻ t : Fin m → S, B_m (t, γ) ∂Measure.pi (fun _ : Fin m ↦ μΛ) by
        simp_rw [hfac]
        exact lintegral_const_mul c (hBm.comp (measurable_id.prodMk measurable_const))] at hpois
      rw [hpois, ← mul_assoc, ← mul_assoc, mul_comm c⁻¹ ((z : ℝ≥0∞) ^ m),
        mul_assoc ((z : ℝ≥0∞) ^ m), ENNReal.inv_mul_cancel hc0 (expNegENNReal_ne_top _), mul_one]
    · rw [indicator_of_notMem hγ, zero_mul, lintegral_eq_zero_of_ae_eq_zero
        (Filter.Eventually.of_forall fun _ ↦ by simp [B_m, F_m, hγ]), mul_zero]
  have hpart (F : PointConfig S → ℝ≥0∞) (ω : PointConfig S) :
      (∑' m : ℕ, (N m).indicator F ω) = F ω := by
    rw [tsum_eq_single ((ω.pts ∩ Λ).ncard) (fun m hm ↦ indicator_of_notMem (Ne.symm hm) _),
      indicator_of_mem (show ω ∈ N (ω.pts ∩ Λ).ncard from rfl)]
  have hterm_m (m : ℕ) : Measurable fun γ : PointConfig S ↦
      E.indicator (1 : PointConfig S → ℝ≥0∞) γ * (c⁻¹ * ∫⁻ ω in N m,
        G (PointConfig.concat Λ ω γ) * windowBoltzmannWeight φ β Λ ω γ ∂π) :=
    (measurable_one.indicator hEm).mul (measurable_const.mul
      ((hG.comp (measurable_concat_of_measurableSet hΛm)).mul
        (measurable_windowBoltzmannWeight hφ_meas β hΛm)).lintegral_prod_left')
  rw [show ∫⁻ ω, G ω ∂P = ∑' m : ℕ, ∫⁻ ω, (N m).indicator G ω ∂P by
      rw [← lintegral_tsum fun m ↦ (hG.indicator (hncard_m m)).aemeasurable]
      exact lintegral_congr fun ω ↦ (hpart G ω).symm,
    tsum_congr hstep, ← lintegral_tsum fun m ↦ (hterm_m m).aemeasurable]
  refine lintegral_congr fun γ ↦ ?_; rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]; congr 2
  have hGγ_m : Measurable fun ω ↦ G (PointConfig.concat Λ ω γ) * windowBoltzmannWeight φ β Λ ω γ :=
    (hG.comp (measurable_concat_of_measurableSet hΛm).of_uncurry_right).mul
      (measurable_windowBoltzmannWeight hφ_meas β hΛm).of_uncurry_right
  simp_rw [← lintegral_indicator (hncard_m _)]
  rw [← lintegral_tsum fun m ↦ (hGγ_m.indicator (hncard_m m)).aemeasurable]
  exact lintegral_congr fun ω ↦ hpart _ ω

/-- **`GNZ ⇒ DLR`**: every probability measure satisfying GNZ for a symmetric jointly measurable
pair potential `φ` on a proper metric Borel space with locally finite atomless `ν` is DLR. -/
theorem SatisfiesGNZ.isContinuumGibbsMeasure (hP : SatisfiesGNZ ν φ z β P) :
    IsContinuumGibbsMeasure ν φ z β P := by
  rw [isContinuumGibbsMeasure_iff]; refine ⟨hP.isProbabilityMeasure, fun Λ hΛb hΛm f hf ↦ ?_⟩
  let h (γ : PointConfig S) : ℝ≥0∞ :=
    ∫⁻ ω, f (PointConfig.concat Λ ω γ) ∂gibbsSpecMeasure ν φ z β Λ γ
  have hh_m : Measurable h := measurable_lintegral_gibbsSpecMeasure ν hφ_meas z β hΛm
    (hf.comp (measurable_concat_of_measurableSet hΛm))
  have hh_inv (ω γ : PointConfig S) : h (PointConfig.concat Λ ω γ) = h γ := by
    dsimp only [h]; rw [← gibbsSpecMeasure_window_compl, PointConfig.window_compl_concat_self,
      gibbsSpecMeasure_window_compl]
    exact lintegral_congr fun η ↦ congrArg f <| by
      rw [← PointConfig.concat_window_compl_right Λ η, PointConfig.window_compl_concat_self,
        PointConfig.concat_window_compl_right]
  rw [hP.lintegral_eq_windowPoisson_boltzmann hφ hφ_meas hΛb hΛm hf,
    hP.lintegral_eq_windowPoisson_boltzmann hφ hφ_meas hΛb hΛm hh_m]
  refine lintegral_congr fun γ ↦ ?_; congr 2
  have hf_m : Measurable fun ω ↦ f (PointConfig.concat Λ ω γ) :=
    hf.comp (measurable_concat_of_measurableSet hΛm).of_uncurry_right
  rw [show ∫⁻ ω, h (PointConfig.concat Λ ω γ) * windowBoltzmannWeight φ β Λ ω γ
      ∂windowPoissonConfigMeasure z ν Λ = h γ * windowPartitionFun ν φ z β Λ γ by
    simp_rw [hh_inv]; rw [windowPartitionFun_def]
    exact lintegral_const_mul (h γ)
      ((measurable_windowBoltzmannWeight hφ_meas β hΛm).of_uncurry_right (y := γ))]
  dsimp only [h]; rw [lintegral_gibbsSpecMeasure ν hφ_meas z β hΛm γ hf_m, mul_right_comm,
    ENNReal.inv_mul_cancel (windowPartitionFun_ne_zero ν φ z β hΛm (measure_ne_top_of_isBounded hΛb)
      γ) (windowPartitionFun_ne_top ν φ z β Λ γ), one_mul]
  exact lintegral_congr fun _ ↦ mul_comm _ _

/-- **Georgii–Nguyen–Zessin equivalence (`DLR ↔ GNZ`)**. -/
theorem isContinuumGibbsMeasure_iff_satisfiesGNZ :
    IsContinuumGibbsMeasure ν φ z β P ↔ SatisfiesGNZ ν φ z β P :=
  ⟨fun hP ↦ hP.satisfiesGNZ ν hφ hφ_meas, fun hP ↦ hP.isContinuumGibbsMeasure hφ hφ_meas⟩
end SymmJointMeas
end MultivariateGNZAndDLR
section RuelleBounds
section GeneralGNZBounds
variable {S : Type*} [Bornology S] [MeasurableSpace S] {ν : Measure S} {φ : S → S → ℝ≥0∞}
  {z β : ℝ≥0} {P : Measure (PointConfig S)}
/-- Univariate reduced Campbell–Ruelle domination bound for any GNZ measure. -/
theorem SatisfiesGNZ.lintegral_tsum_le (hP : SatisfiesGNZ ν φ z β P)
    {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂P ≤
      (z : ℝ≥0∞) * ∫⁻ x, ∫⁻ ω, F (x, ω) ∂P ∂ν := by
  rw [hP.lintegral_tsum_eq hF]; gcongr with x ω
  exact mul_le_of_le_one_right' (insertionBoltzmannFactor_le_one φ β x ω)

theorem SatisfiesGNZ.lintegral_tsum_pts_le (hP : SatisfiesGNZ ν φ z β P) {g : S → ℝ≥0∞}
    (hg : Measurable g) : ∫⁻ ω, (∑' x : ω.pts, g x.val) ∂P ≤ (z : ℝ≥0∞) * ∫⁻ x, g x ∂ν := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  simpa using hP.lintegral_tsum_le (F := fun p ↦ g p.1) (hg.comp measurable_fst)

theorem SatisfiesGNZ.lintegral_tsum_window_pts_le (hP : SatisfiesGNZ ν φ z β P) {B : Set S}
    (hB : MeasurableSet B) {g : S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∑' x : ↑(ω.pts ∩ B), g x.val) ∂P ≤ (z : ℝ≥0∞) * ∫⁻ x in B, g x ∂ν := by
  simp_rw [fun ω : PointConfig S ↦ tsum_inter_eq_indicator ω.pts B g, ← lintegral_indicator hB]
  exact hP.lintegral_tsum_pts_le (hg.indicator hB)

theorem SatisfiesGNZ.lintegral_one_sub_insertionBoltzmannFactor_le (hP : SatisfiesGNZ ν φ z β P)
    {x : S} (hφx : Measurable (φ x)) :
    ∫⁻ ω, (1 - insertionBoltzmannFactor φ β x ω) ∂P ≤ (z : ℝ≥0∞) * ∫⁻ y, mayerFun φ β x y ∂ν :=
  (lintegral_mono fun ω ↦ one_sub_insertionBoltzmannFactor_le_tsum_mayerFun φ β x ω).trans
    (hP.lintegral_tsum_pts_le (measurable_mayerFun_left β hφx))

/-- Windowed Mayer tail bound on measurable `B`. -/
theorem SatisfiesGNZ.lintegral_one_sub_insertionBoltzmannFactor_window_le
    (hP : SatisfiesGNZ ν φ z β P) {B : Set S} (hB : MeasurableSet B) {x : S}
    (hφx : Measurable (φ x)) : ∫⁻ ω, (1 - insertionBoltzmannFactor φ β x (ω.window B)) ∂P ≤
      (z : ℝ≥0∞) * ∫⁻ y in B, mayerFun φ β x y ∂ν :=
  (lintegral_mono fun ω ↦ (one_sub_insertionBoltzmannFactor_le_tsum_mayerFun φ β x
    (ω.window B)).trans_eq (tsum_set_congr (PointConfig.pts_window B ω) (mayerFun φ β x))).trans
    (hP.lintegral_tsum_window_pts_le hB (measurable_mayerFun_left β hφx))
end GeneralGNZBounds
section ProperRuelleBounds
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
theorem SatisfiesGNZ.lintegral_tsum_distinctTuples_le {ν : Measure S} [SigmaFinite ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : SatisfiesGNZ ν φ z β P) (m : ℕ) {F : (Fin m → S) × PointConfig S → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ ω, (∑' t : distinctTuples m ω.pts, F (t.val, ω.eraseSet (range t.val))) ∂P ≤
      (z : ℝ≥0∞) ^ m * ∫⁻ t : Fin m → S, ∫⁻ ω, F (t, ω) ∂P ∂Measure.pi (fun _ : Fin m ↦ ν) := by
  rw [hP.lintegral_tsum_distinctTuples_eq hφ hφ_meas m hF]; gcongr
  exact mul_le_of_le_one_right' (expNegENNReal_le_one _)

/-- `m`-point Ruelle factorial correlation bound for `g : (Fin m → S) → ℝ≥0∞`. -/
theorem SatisfiesGNZ.lintegral_tsum_distinctTuples_pts_le {ν : Measure S} [SigmaFinite ν]
    {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) {z β : ℝ≥0} {P : Measure (PointConfig S)}
    (hP : SatisfiesGNZ ν φ z β P) (m : ℕ) {g : (Fin m → S) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∑' t : distinctTuples m ω.pts, g t.val) ∂P ≤
      (z : ℝ≥0∞) ^ m * ∫⁻ t : Fin m → S, g t ∂Measure.pi (fun _ : Fin m ↦ ν) := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  simpa using hP.lintegral_tsum_distinctTuples_le hφ hφ_meas m (F := fun p ↦ g p.1)
    (hg.comp measurable_fst)

omit [ProperSpace S] [BorelSpace S] in
private lemma boundaryIntensity_le (ν : Measure S) (φ : S → S → ℝ≥0∞) (β : ℝ≥0) (Λ : Set S)
    (γ : PointConfig S) :
    (ν.restrict Λ).withDensity (fun x ↦ insertionBoltzmannFactor φ β x (γ.window Λᶜ)) ≤
      ν.restrict Λ := by
  simpa using withDensity_mono (μ := ν.restrict Λ)
    (Filter.Eventually.of_forall fun x ↦ insertionBoltzmannFactor_le_one φ β x (γ.window Λᶜ))
section FiniteVolumeBounds
variable (ν : Measure S) [IsLocallyFiniteMeasure ν] [NullSingletonClass ν]
  {φ : S → S → ℝ≥0∞} (hφ : IsSymmetricPairPotential φ) (hφ_meas : Measurable (Function.uncurry φ))
  (z β : ℝ≥0) {Λ : Set S} (hΛ : MeasurableSet Λ) (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S)
include hφ hφ_meas hΛ hνΛ
theorem lintegral_tsum_gibbsSpecMeasure_le {F : S × PointConfig S → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂gibbsSpecMeasure ν φ z β Λ γ ≤
      (z : ℝ≥0∞) * ∫⁻ x in Λ, ∫⁻ ω, F (x, ω) ∂gibbsSpecMeasure ν φ z β Λ γ ∂ν := by
  refine ((satisfiesGNZ_gibbsSpecMeasure ν hφ hφ_meas z β hΛ hνΛ γ).lintegral_tsum_le hF).trans ?_
  gcongr; exact boundaryIntensity_le ν φ β Λ γ

theorem lintegral_tsum_distinctTuples_gibbsSpecMeasure_le (m : ℕ) {g : (Fin m → S) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, (∑' t : distinctTuples m ω.pts, g t.val) ∂gibbsSpecMeasure ν φ z β Λ γ ≤
      (z : ℝ≥0∞) ^ m * ∫⁻ t in Set.univ.pi (fun _ : Fin m ↦ Λ), g t
        ∂Measure.pi (fun _ : Fin m ↦ ν) := by
  have : IsFiniteMeasure ((ν.restrict Λ).withDensity
      fun x ↦ insertionBoltzmannFactor φ β x (γ.window Λᶜ)) :=
    ⟨lt_of_le_of_lt (boundaryIntensity_le ν φ β Λ γ univ)
      (by rw [Measure.restrict_apply_univ]; exact hνΛ.lt_top)⟩
  refine ((satisfiesGNZ_gibbsSpecMeasure ν hφ hφ_meas z β hΛ hνΛ γ
      ).lintegral_tsum_distinctTuples_pts_le hφ hφ_meas m hg).trans
    (mul_le_mul' le_rfl (by rw [Measure.restrict_pi_pi]; exact
      lintegral_pi_mono_measure (boundaryIntensity_le ν φ β Λ γ) m hg))

theorem lintegral_tsum_distinctTuples_window_gibbsSpecMeasure_le (m : ℕ) {g : (Fin m → S) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ ω, (∑' t : distinctTuples m (ω.pts ∩ Λ), g t.val) ∂gibbsSpecMeasure ν φ z β Λ γ ≤
      (z : ℝ≥0∞) ^ m * ∫⁻ t in Set.univ.pi (fun _ : Fin m ↦ Λ), g t
        ∂Measure.pi (fun _ : Fin m ↦ ν) := by
  rw [lintegral_congr_ae <| (ae_window_eq_self_gibbsSpecMeasure ν φ z β hΛ γ).mono fun ω hω ↦ by
    rw [show ω.pts ∩ Λ = ω.pts by rw [← PointConfig.pts_window, hω]]]
  exact lintegral_tsum_distinctTuples_gibbsSpecMeasure_le ν hφ hφ_meas z β hΛ hνΛ γ m hg

theorem lintegral_one_sub_insertionBoltzmannFactor_window_gibbsSpecMeasure_le
    {B : Set S} (hB : MeasurableSet B) (x : S) :
    ∫⁻ ω, (1 - insertionBoltzmannFactor φ β x (ω.window B)) ∂gibbsSpecMeasure ν φ z β Λ γ ≤
      (z : ℝ≥0∞) * ∫⁻ y in B ∩ Λ, mayerFun φ β x y ∂ν := by
  refine ((satisfiesGNZ_gibbsSpecMeasure ν hφ hφ_meas z β hΛ hνΛ γ
      ).lintegral_one_sub_insertionBoltzmannFactor_window_le hB
        (hφ_meas.comp (measurable_const.prodMk measurable_id))).trans ?_
  have hle := Measure.restrict_mono Subset.rfl (boundaryIntensity_le ν φ β Λ γ) (s := B)
  rw [Measure.restrict_restrict hB] at hle; gcongr
end FiniteVolumeBounds
end ProperRuelleBounds
end RuelleBounds
section AuthorizedConfigurations
section AuthDefs
variable {S : Type*} [Bornology S]
/-- A configuration `ω` is **pair-authorized** for forbidden pair set `A ⊆ S × S` if no two
distinct particles `(x, y)` of `ω` belong to `A`. -/
def IsAuthorizedPairConfig (A : Set (S × S)) (ω : PointConfig S) : Prop :=
  ∀ x ∈ ω.pts, ∀ y ∈ ω.pts, x ≠ y → (x, y) ∉ A

/-- The set of pair-authorized configurations for forbidden pair set `A ⊆ S × S`. -/
def authorizedPairConfigs (A : Set (S × S)) : Set (PointConfig S) :=
  {ω | IsAuthorizedPairConfig A ω}

@[grind =] theorem isAuthorizedPairConfig_iff {A : Set (S × S)} {ω : PointConfig S} :
    IsAuthorizedPairConfig A ω ↔ ∀ x ∈ ω.pts, ∀ y ∈ ω.pts, x ≠ y → (x, y) ∉ A := Iff.rfl

@[simp, grind =] theorem mem_authorizedPairConfigs_iff {A : Set (S × S)} {ω : PointConfig S} :
    ω ∈ authorizedPairConfigs A ↔ IsAuthorizedPairConfig A ω := Iff.rfl

@[simp] theorem isAuthorizedPairConfig_empty (A : Set (S × S)) :
    IsAuthorizedPairConfig A PointConfig.empty := fun _ hx ↦ by simp at hx

@[simp] theorem isAuthorizedPairConfig_singleton (A : Set (S × S)) (x : S) :
    IsAuthorizedPairConfig A (PointConfig.singleton x) := fun _ ha _ hb hne ↦ by
  simp at ha hb; exact False.elim (hne (ha.trans hb.symm))

theorem isAuthorizedPairConfig_antitone {A B : Set (S × S)} (hAB : A ⊆ B) {ω : PointConfig S}
    (hω : IsAuthorizedPairConfig B ω) : IsAuthorizedPairConfig A ω :=
  fun x hx y hy hne hA ↦ hω x hx y hy hne (hAB hA)

theorem IsAuthorizedPairConfig.window {A : Set (S × S)} {ω : PointConfig S}
    (hω : IsAuthorizedPairConfig A ω) (Λ : Set S) : IsAuthorizedPairConfig A (ω.window Λ) :=
  fun x hx y hy hne ↦ by
    simp only [PointConfig.pts_window, mem_inter_iff] at hx hy; exact hω x hx.1 y hy.1 hne
variable {E : Type*} [Sub E] [Bornology E]
/-- A configuration `ω` is **authorized** for forbidden difference set `A ⊆ E` if no two distinct
particles `x, y ∈ ω` satisfy `x - y ∈ A`. -/
def IsAuthorizedConfig (A : Set E) (ω : PointConfig E) : Prop :=
  ∀ x ∈ ω.pts, ∀ y ∈ ω.pts, x ≠ y → x - y ∉ A

/-- The set of authorized configurations for forbidden difference set `A ⊆ E`. -/
def authorizedConfigs (A : Set E) : Set (PointConfig E) := {ω | IsAuthorizedConfig A ω}

@[grind =] theorem isAuthorizedConfig_iff {A : Set E} {ω : PointConfig E} :
    IsAuthorizedConfig A ω ↔ ∀ x ∈ ω.pts, ∀ y ∈ ω.pts, x ≠ y → x - y ∉ A := Iff.rfl

@[simp, grind =] theorem mem_authorizedConfigs_iff {A : Set E} {ω : PointConfig E} :
    ω ∈ authorizedConfigs A ↔ IsAuthorizedConfig A ω := Iff.rfl

theorem isAuthorizedConfig_iff_pair {A : Set E} {ω : PointConfig E} :
    IsAuthorizedConfig A ω ↔ IsAuthorizedPairConfig {p : E × E | p.1 - p.2 ∈ A} ω := Iff.rfl

theorem authorizedConfigs_eq_authorizedPairConfigs (A : Set E) :
    authorizedConfigs A = authorizedPairConfigs {p : E × E | p.1 - p.2 ∈ A} := (rfl)

@[simp] theorem isAuthorizedConfig_empty (A : Set E) :
    IsAuthorizedConfig A PointConfig.empty := fun _ hx ↦ by simp at hx

@[simp] theorem isAuthorizedConfig_singleton (A : Set E) (x : E) :
    IsAuthorizedConfig A (PointConfig.singleton x) :=
  isAuthorizedPairConfig_singleton {p : E × E | p.1 - p.2 ∈ A} x

theorem isAuthorizedConfig_antitone {A B : Set E} (hAB : A ⊆ B) {ω : PointConfig E}
    (hω : IsAuthorizedConfig B ω) : IsAuthorizedConfig A ω :=
  fun x hx y hy hne hA ↦ hω x hx y hy hne (hAB hA)

theorem IsAuthorizedConfig.window {A : Set E} {ω : PointConfig E} (hω : IsAuthorizedConfig A ω)
    (Λ : Set E) : IsAuthorizedConfig A (ω.window Λ) :=
  isAuthorizedConfig_iff_pair.mpr ((isAuthorizedConfig_iff_pair.mp hω).window Λ)
end AuthDefs
section AuthMeasure
variable {S : Type*} [MetricSpace S] [ProperSpace S] [MeasurableSpace S] [BorelSpace S]
/-- On a proper metric Borel space, `authorizedPairConfigs A` is measurable for measurable `A`. -/
theorem measurableSet_authorizedPairConfigs {A : Set (S × S)} (hA : MeasurableSet A) :
    MeasurableSet (authorizedPairConfigs A) := by
  let F : S × PointConfig S → ℝ≥0∞ := fun p ↦ ∑' y : p.2.pts, A.indicator 1 (p.1, y.val)
  have heq : authorizedPairConfigs A = {ω | ∑' x : ω.pts, F (x.val, ω.erasePt x.val) = 0} := by
    ext ω; simp only [mem_authorizedPairConfigs_iff, isAuthorizedPairConfig_iff, mem_ofPred_eq, F,
      tsum_eq_zero_iff, Subtype.forall, PointConfig.pts_erasePt, Set.mem_sdiff, mem_singleton_iff]
    refine ⟨fun h x hx y ⟨hy, hyx⟩ ↦ indicator_of_notMem (h x hx y hy (Ne.symm hyx)) _,
      fun h x hx y hy hxy hAxy ↦ ?_⟩
    have h0 := h x hx y ⟨hy, Ne.symm hxy⟩
    rw [indicator_of_mem hAxy, Pi.one_apply] at h0; exact one_ne_zero h0
  rw [heq]; exact measurableSet_eq_fun (measurable_tsum_erasePt
    (measurable_tsum_pts_prod S (measurable_one.indicator hA))) measurable_const
variable {ν : Measure S} {φ : S → S → ℝ≥0∞} {z β : ℝ≥0} {P : Measure (PointConfig S)}
  {A : Set (S × S)}
/-- Any GNZ measure with `β ≠ 0` assigns measure `0` to `(authorizedPairConfigs A)ᶜ` whenever
`φ = ⊤` on `A`. -/
theorem SatisfiesGNZ.measure_compl_authorizedPairConfigs_eq_zero (hβ : β ≠ 0)
    (hP : SatisfiesGNZ ν φ z β P) (hA : MeasurableSet A) (hA_top : ∀ x y, (x, y) ∈ A → φ x y = ⊤) :
    P (authorizedPairConfigs A)ᶜ = 0 := by
  let F : S × PointConfig S → ℝ≥0∞ := fun p ↦ ∑' y : p.2.pts, A.indicator 1 (p.1, y.val)
  have hF : Measurable F := measurable_tsum_pts_prod S (measurable_one.indicator hA)
  have hrhs_zero (x : S) (ω : PointConfig S) : F (x, ω) * insertionBoltzmannFactor φ β x ω = 0 := by
    by_cases h0 : F (x, ω) = 0
    · rw [h0, zero_mul]
    · obtain ⟨y, hy⟩ : ∃ y : ω.pts, A.indicator (1 : S × S → ℝ≥0∞) (x, y.val) ≠ 0 := by
        by_contra hall; push Not at hall; exact h0 (tsum_eq_zero_iff.mpr hall)
      have hxy : (x, y.val) ∈ A := by_contra fun hnot ↦ hy (indicator_of_notMem hnot _)
      have htop : insertionPairEnergy φ x ω = ⊤ := top_unique <| by
        rw [← hA_top x y.val hxy, insertionPairEnergy_def]
        exact le_tsum (fun u : ω.pts ↦ φ x u.val) y
      rw [insertionBoltzmannFactor_def, htop, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hβ),
        expNegENNReal_top, mul_zero]
  have hlhs_zero : ∫⁻ ω, (∑' x : ω.pts, F (x.val, ω.erasePt x.val)) ∂P = 0 := by
    rw [hP.lintegral_tsum_eq hF]; simp_rw [hrhs_zero, lintegral_zero, mul_zero]
  refine le_antisymm ((lintegral_indicator_one (measurableSet_authorizedPairConfigs hA).compl).symm
    ▸ (lintegral_mono fun ω ↦ ?_).trans_eq hlhs_zero) bot_le
  by_cases hω : ω ∈ (authorizedPairConfigs A)ᶜ
  · rw [indicator_of_mem hω, Pi.one_apply]
    have hnot : ¬ IsAuthorizedPairConfig A ω := hω
    simp only [isAuthorizedPairConfig_iff, not_forall, Classical.not_not] at hnot
    obtain ⟨x, hx, y, hy, hxy, hAxy⟩ := hnot
    have hy_er : y ∈ (ω.erasePt x).pts := by rw [PointConfig.pts_erasePt]; exact ⟨hy, Ne.symm hxy⟩
    exact (show (1 : ℝ≥0∞) = A.indicator 1 (x, y) by rw [indicator_of_mem hAxy]; rfl).trans_le
      ((le_tsum (fun u : (ω.erasePt x).pts ↦ A.indicator 1 (x, u.val)) ⟨y, hy_er⟩).trans
        (le_tsum (fun u : ω.pts ↦ F (u.val, ω.erasePt u.val)) ⟨x, hx⟩))
  · rw [indicator_of_notMem hω]; exact bot_le

theorem SatisfiesGNZ.ae_isAuthorizedPairConfig (hβ : β ≠ 0) (hP : SatisfiesGNZ ν φ z β P)
    (hA : MeasurableSet A) (hA_top : ∀ x y, (x, y) ∈ A → φ x y = ⊤) :
    ∀ᵐ ω ∂P, IsAuthorizedPairConfig A ω :=
  ae_iff.mpr (hP.measure_compl_authorizedPairConfigs_eq_zero hβ hA hA_top)

theorem IsContinuumGibbsMeasure.measure_compl_authorizedPairConfigs_eq_zero
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (hβ : β ≠ 0)
    (hP : IsContinuumGibbsMeasure ν φ z β P) (hA : MeasurableSet A)
    (hA_top : ∀ x y, (x, y) ∈ A → φ x y = ⊤) : P (authorizedPairConfigs A)ᶜ = 0 :=
  (hP.satisfiesGNZ ν hφ hφ_meas).measure_compl_authorizedPairConfigs_eq_zero hβ hA hA_top

theorem gibbsSpecMeasure_compl_authorizedPairConfigs_eq_zero (ν : Measure S)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (z : ℝ≥0) (hβ : β ≠ 0) {Λ : Set S}
    (hΛ : MeasurableSet Λ) (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig S) (hA : MeasurableSet A)
    (hA_top : ∀ x y, (x, y) ∈ A → φ x y = ⊤) :
    gibbsSpecMeasure ν φ z β Λ γ (authorizedPairConfigs A)ᶜ = 0 :=
  (satisfiesGNZ_gibbsSpecMeasure ν hφ hφ_meas z β hΛ hνΛ γ
    ).measure_compl_authorizedPairConfigs_eq_zero hβ hA hA_top
end AuthMeasure
section AuthDiffMeasure
variable {E : Type*} [Sub E] [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSub₂ E] {ν : Measure E} {φ : E → E → ℝ≥0∞} {z β : ℝ≥0}
  {P : Measure (PointConfig E)} {A : Set E}
theorem measurableSet_authorizedConfigs (hA : MeasurableSet A) :
    MeasurableSet (authorizedConfigs A) := measurableSet_authorizedPairConfigs (measurable_sub hA)

theorem SatisfiesGNZ.measure_compl_authorizedConfigs_eq_zero (hβ : β ≠ 0)
    (hP : SatisfiesGNZ ν φ z β P) (hA : MeasurableSet A) (hA_top : ∀ x y, x - y ∈ A → φ x y = ⊤) :
    P (authorizedConfigs A)ᶜ = 0 :=
  hP.measure_compl_authorizedPairConfigs_eq_zero hβ (measurable_sub hA) hA_top

theorem SatisfiesGNZ.ae_isAuthorizedConfig (hβ : β ≠ 0) (hP : SatisfiesGNZ ν φ z β P)
    (hA : MeasurableSet A) (hA_top : ∀ x y, x - y ∈ A → φ x y = ⊤) :
    ∀ᵐ ω ∂P, IsAuthorizedConfig A ω :=
  ae_iff.mpr (hP.measure_compl_authorizedConfigs_eq_zero hβ hA hA_top)

theorem IsContinuumGibbsMeasure.measure_compl_authorizedConfigs_eq_zero
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (hβ : β ≠ 0)
    (hP : IsContinuumGibbsMeasure ν φ z β P) (hA : MeasurableSet A)
    (hA_top : ∀ x y, x - y ∈ A → φ x y = ⊤) : P (authorizedConfigs A)ᶜ = 0 :=
  hP.measure_compl_authorizedPairConfigs_eq_zero hφ hφ_meas hβ (measurable_sub hA) hA_top

theorem gibbsSpecMeasure_compl_authorizedConfigs_eq_zero (ν : Measure E)
    [IsLocallyFiniteMeasure ν] [NullSingletonClass ν] (hφ : IsSymmetricPairPotential φ)
    (hφ_meas : Measurable (Function.uncurry φ)) (z : ℝ≥0) (hβ : β ≠ 0) {Λ : Set E}
    (hΛ : MeasurableSet Λ) (hνΛ : ν Λ ≠ ⊤) (γ : PointConfig E) (hA : MeasurableSet A)
    (hA_top : ∀ x y, x - y ∈ A → φ x y = ⊤) :
    gibbsSpecMeasure ν φ z β Λ γ (authorizedConfigs A)ᶜ = 0 :=
  gibbsSpecMeasure_compl_authorizedPairConfigs_eq_zero ν hφ hφ_meas z hβ hΛ hνΛ γ
    (measurable_sub hA) hA_top
end AuthDiffMeasure
end AuthorizedConfigurations
section Witnesses
theorem exists_satisfiesGNZ :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (_ : ProperSpace S) (_ : MeasurableSpace S)
      (_ : BorelSpace S) (ν : Measure S) (_ : IsLocallyFiniteMeasure ν) (_ : NullSingletonClass ν)
      (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S)),
      z ≠ 0 ∧ β ≠ 0 ∧ SatisfiesGNZ ν φ z β P :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume,
    inferInstance, inferInstance, fun _ _ ↦ 0, 1, 1, poissonConfigMeasure 1 (volume : Measure ℝ),
    one_ne_zero, one_ne_zero, satisfiesGNZ_poissonConfigMeasure_of_zero_potential volume 1 1⟩

theorem exists_not_satisfiesGNZ :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (_ : ProperSpace S) (_ : MeasurableSpace S)
      (_ : BorelSpace S) (ν : Measure S) (_ : IsLocallyFiniteMeasure ν) (_ : NullSingletonClass ν)
      (φ : S → S → ℝ≥0∞) (z β : ℝ≥0) (P : Measure (PointConfig S)),
      IsProbabilityMeasure P ∧ z ≠ 0 ∧ ¬ SatisfiesGNZ ν φ z β P := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, volume,
    inferInstance, inferInstance, fun _ _ ↦ 0, 1, 1, Measure.dirac PointConfig.empty,
    inferInstance, one_ne_zero, fun h ↦ ?_⟩
  let F : ℝ × PointConfig ℝ → ℝ≥0∞ := fun p ↦ (Icc (0 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) p.1
  have hF : Measurable F := (measurable_one.indicator measurableSet_Icc).comp measurable_fst
  have hgnz := h.lintegral_tsum_eq hF
  rw [lintegral_dirac' PointConfig.empty (measurable_tsum_erasePt hF),
    tsum_eq_zero_iff.mpr fun x ↦ False.elim (by simpa using x.property)] at hgnz
  simp [F, insertionBoltzmannFactor_zero_potential, lintegral_indicator_one measurableSet_Icc]
    at hgnz

theorem exists_isAuthorizedPairConfig :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (A : Set (S × S)) (ω : PointConfig S),
      A.Nonempty ∧ (∃ x y, x ∈ ω.pts ∧ y ∈ ω.pts ∧ x ≠ y) ∧ IsAuthorizedPairConfig A ω := by
  let ω : PointConfig ℝ := (PointConfig.singleton 0).insertPt 2
  refine ⟨ℝ, inferInstance, inferInstance, {p : ℝ × ℝ | dist p.1 p.2 < 1}, ω,
    ⟨(0, 0), by simp⟩, ⟨0, 2, by simp [ω], by simp [ω], by norm_num⟩, fun x hx y hy hne hlt ↦ ?_⟩
  rcases (by simpa [ω] using hx : x = 2 ∨ x = 0) with rfl | rfl <;>
    rcases (by simpa [ω] using hy : y = 2 ∨ y = 0) with rfl | rfl <;>
    first | exact hne rfl | norm_num [Real.dist_eq] at hlt

theorem exists_not_isAuthorizedPairConfig :
    ∃ (S : Type) (_ : Nontrivial S) (_ : MetricSpace S) (A : Set (S × S)) (ω : PointConfig S),
      ¬ IsAuthorizedPairConfig A ω :=
  let ω : PointConfig ℝ := (PointConfig.singleton 0).insertPt (1 / 2)
  ⟨ℝ, inferInstance, inferInstance, {p : ℝ × ℝ | dist p.1 p.2 < 1}, ω, fun h ↦
    h (1 / 2) (by simp [ω]) 0 (by simp [ω]) (by norm_num) (by norm_num [Real.dist_eq])⟩

theorem exists_isAuthorizedConfig :
    ∃ (E : Type) (_ : Nontrivial E) (_ : Sub E) (_ : Bornology E) (A : Set E) (ω : PointConfig E),
      A.Nonempty ∧ (∃ x y, x ∈ ω.pts ∧ y ∈ ω.pts ∧ x ≠ y) ∧ IsAuthorizedConfig A ω := by
  let ω : PointConfig ℝ := (PointConfig.singleton 0).insertPt 2
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, Ioo (-1 : ℝ) 1, ω,
    ⟨0, by norm_num⟩, ⟨0, 2, by simp [ω], by simp [ω], by norm_num⟩, fun x hx y hy hne hmem ↦ ?_⟩
  rcases (by simpa [ω] using hx : x = 2 ∨ x = 0) with rfl | rfl <;>
    rcases (by simpa [ω] using hy : y = 2 ∨ y = 0) with rfl | rfl <;>
    first | exact hne rfl | norm_num at hmem

theorem exists_not_isAuthorizedConfig :
    ∃ (E : Type) (_ : Nontrivial E) (_ : Sub E) (_ : Bornology E) (A : Set E) (ω : PointConfig E),
      ¬ IsAuthorizedConfig A ω :=
  let ω : PointConfig ℝ := (PointConfig.singleton 0).insertPt (1 / 2)
  ⟨ℝ, inferInstance, inferInstance, inferInstance, Ioo (-1 : ℝ) 1, ω, fun h ↦
    h (1 / 2) (by simp [ω]) 0 (by simp [ω]) (by norm_num) (by norm_num)⟩
end Witnesses
end ProbabilityTheory
