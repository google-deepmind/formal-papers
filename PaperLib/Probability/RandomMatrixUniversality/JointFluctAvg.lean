module

public import PaperLib.Probability.RandomMatrixUniversality.EdgeResMonomial

/-!
# High-Moment Fluctuation Averaging for Real Symmetric Wigner Ensembles

This module proves the high-moment fluctuation averaging inequality
`fluctuation_averaging_real_wigner` for standard real symmetric Wigner ensembles across the entire
2D spectral domain `|z.re| ≤ N`, `N⁻¹ ≤ z.im ≤ 10`:

1. **Uniform constants and singleton combinatorics**: explicit constants `fluctAvgMainConst`,
   `fluctAvgTailConst`, `fluctAvgTailExp`, and the singleton-tuple cardinality bound
   `card_singleton_tuples_le`.
2. **Single-factor `L^{2p}` estimate and main theorem** (`fluctuation_averaging_real_wigner`):
   exact vanishing of non-surviving monomial tuples by `integral_sub_condExpRow_mul_indep_eq_zero`
   and AM-GM combination of good-event and bad-event estimates.

## Main declarations

* `ProbabilityTheory.fluctAvgMainConst`, `ProbabilityTheory.fluctAvgTailConst`,
  `ProbabilityTheory.fluctAvgTailExp`: explicit uniform constants for fluctuation averaging.
* `ProbabilityTheory.fluctuation_averaging_real_wigner`: `2p`-th moment bound for
  `m_sc(z) * N⁻¹ ∑_i jeRowFluct N x z i`.
-/

public section
noncomputable section

open Complex MeasureTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### Section 1: Singleton Combinatorics and Fluctuation Averaging -/

section FluctuationAveraging

/-- Main-term constant `fluctAvgMainConst p` in the `2p`-th moment fluctuation averaging bound. -/
def fluctAvgMainConst (p : ℕ) : ℝ :=
  (2 * p + 1 : ℝ) * (2 * p : ℝ) ^ (2 * p) * (8 * p + 2 : ℝ) ^ (4 * p ^ 2) *
    (4 * (3 / 2 : ℝ) ^ (4 * p + 2)) ^ (2 * p)

/-- Definitional expansion of `fluctAvgMainConst`. -/
theorem fluctAvgMainConst_def (p : ℕ) :
    fluctAvgMainConst p =
      (2 * p + 1 : ℝ) * (2 * p : ℝ) ^ (2 * p) * (8 * p + 2 : ℝ) ^ (4 * p ^ 2) *
        (4 * (3 / 2 : ℝ) ^ (4 * p + 2)) ^ (2 * p) := by rfl

/-- Positivity of `fluctAvgMainConst p` for `1 ≤ p`. -/
theorem fluctAvgMainConst_pos {p : ℕ} (hp : 1 ≤ p) : 0 < fluctAvgMainConst p := by
  rw [fluctAvgMainConst_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  positivity

/-- Auxiliary single-factor tail constant in `fluctAvgTailConst`. -/
private def fluctAvgFactorTailConst (p : ℕ) (μ : ℕ → ℝ) : ℝ :=
  4 * (1 + (13 : ℝ) ^ (4 * p * (4 * p + 2)) * (2 : ℝ) ^ (8 * p * (4 * p + 2) + 1) *
    (1 + μ (8 * p * (4 * p + 2))))

/-- Tail-term constant `fluctAvgTailConst p μ` in the `2p`-th moment fluctuation averaging
bound. -/
def fluctAvgTailConst (p : ℕ) (μ : ℕ → ℝ) : ℝ :=
  (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * (2 * p : ℝ) *
    (4 * (3 / 2 : ℝ) ^ (4 * p + 2) +
      4 * (1 + (13 : ℝ) ^ (4 * p * (4 * p + 2)) * (2 : ℝ) ^ (8 * p * (4 * p + 2) + 1) *
        (1 + μ (8 * p * (4 * p + 2))))) ^ (2 * p)

/-- Definitional expansion of `fluctAvgTailConst`. -/
theorem fluctAvgTailConst_def (p : ℕ) (μ : ℕ → ℝ) :
    fluctAvgTailConst p μ =
      (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * (2 * p : ℝ) *
        (4 * (3 / 2 : ℝ) ^ (4 * p + 2) +
          4 * (1 + (13 : ℝ) ^ (4 * p * (4 * p + 2)) * (2 : ℝ) ^ (8 * p * (4 * p + 2) + 1) *
            (1 + μ (8 * p * (4 * p + 2))))) ^ (2 * p) := by rfl

/-- Polynomial exponent of `N` in the bad-event tail of fluctuation averaging. -/
def fluctAvgTailExp (p : ℕ) : ℕ :=
  2 * p * (24 * p + 13)

/-- Definitional expansion of `fluctAvgTailExp`. -/
theorem fluctAvgTailExp_def (p : ℕ) :
    fluctAvgTailExp p = 2 * p * (24 * p + 13) := by rfl

/-- `fluctAvgTailExp 0 = 0`. -/
@[simp]
theorem fluctAvgTailExp_zero : fluctAvgTailExp 0 = 0 := by
  rw [fluctAvgTailExp_def]

/-- Positivity of `fluctAvgTailConst p μ` when `1 ≤ p` and `0 ≤ μ (8 * p * (4 * p + 2))`. -/
theorem fluctAvgTailConst_pos {p : ℕ} (hp : 1 ≤ p) {μ : ℕ → ℝ}
    (hμ : 0 ≤ μ (8 * p * (4 * p + 2))) : 0 < fluctAvgTailConst p μ := by
  rw [fluctAvgTailConst_def]
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  positivity

/-- Optional complex conjugation helper. -/
private def conjIf (b : Bool) (c : ℂ) : ℂ :=
  if b then conj c else c

private lemma norm_conjIf (b : Bool) (c : ℂ) : ‖conjIf b c‖ = ‖c‖ := by
  cases b <;> simp [conjIf]

private lemma continuous_conjIf (b : Bool) : Continuous (conjIf b) := by
  cases b
  · exact continuous_id
  · exact Complex.continuous_conj

private lemma conjIf_sum {α : Type*} (b : Bool) (s : Finset α) (f : α → ℂ) :
    conjIf b (∑ a ∈ s, f a) = ∑ a ∈ s, conjIf b (f a) := by
  cases b <;> simp [conjIf]

private lemma fluctRow_conjIf {N : ℕ} (ν : UpperTri N → Measure ℝ) (i : Fin N)
    (b : Bool) (f : (UpperTri N → ℝ) → ℂ) (x : UpperTri N → ℝ) :
    conjIf b (fluctRow ν i f x) = fluctRow ν i (fun u ↦ conjIf b (f u)) x := by
  cases b
  · rfl
  · simp only [conjIf, ↓reduceIte, fluctRow_conj]

/-- Set of singleton values of an index tuple `i : Fin m → Fin N`. -/
private def singletonSet {N m : ℕ} (i : Fin m → Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun k : Fin N ↦ (Finset.univ.filter fun r : Fin m ↦ i r = k).card = 1

private lemma singletonSet_subset_image {N m : ℕ} (i : Fin m → Fin N) :
    singletonSet i ⊆ Finset.univ.image i := by
  intro k hk
  rw [singletonSet, Finset.mem_filter] at hk
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hk.2]; norm_num : 0 < _)
  rw [Finset.mem_filter] at hr
  exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr.2⟩

/-- Any tuple `i : Fin m → Fin N` with `ℓ` singletons hits at most `(m + ℓ) / 2` distinct
values. -/
private lemma card_image_le_of_singletonSet {N m : ℕ} (i : Fin m → Fin N) :
    2 * (Finset.univ.image i).card ≤ m + (singletonSet i).card := by
  have hpart : m =
      ∑ k ∈ Finset.univ.image i, (Finset.univ.filter fun r : Fin m ↦ i r = k).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := Finset.univ.image i)
      (f := i) (fun r _ ↦ Finset.mem_image_of_mem i (Finset.mem_univ r))
    simpa [Finset.card_fin] using h1
  have hsub : singletonSet i ⊆ Finset.univ.image i := singletonSet_subset_image i
  have hsum_ge : ∑ k ∈ Finset.univ.image i,
        (Finset.univ.filter fun r : Fin m ↦ i r = k).card ≥
      ∑ k ∈ Finset.univ.image i, (if k ∈ singletonSet i then 1 else 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hk
    have hpos : 1 ≤ (Finset.univ.filter fun r0 : Fin m ↦ i r0 = k).card :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    split_ifs with hs
    · exact hpos
    · rw [singletonSet, Finset.mem_filter] at hs
      have hne : (Finset.univ.filter fun r0 : Fin m ↦ i r0 = k).card ≠ 1 := fun h1 ↦
        hs ⟨Finset.mem_univ k, h1⟩
      omega
  have hif : ∑ k ∈ Finset.univ.image i, (if k ∈ singletonSet i then (1 : ℕ) else 2) +
      (singletonSet i).card = 2 * (Finset.univ.image i).card := by
    have hadd : ∑ k ∈ Finset.univ.image i,
        ((if k ∈ singletonSet i then (1 : ℕ) else 2) +
          (if k ∈ singletonSet i then (1 : ℕ) else 0)) =
        2 * (Finset.univ.image i).card := by
      have : ∀ k, (if k ∈ singletonSet i then (1 : ℕ) else 2) +
          (if k ∈ singletonSet i then (1 : ℕ) else 0) = 2 := fun k ↦ by split_ifs <;> omega
      simp_rw [this]
      simp [mul_comm]
    rw [Finset.sum_add_distrib] at hadd
    have h2 : ∑ k ∈ Finset.univ.image i, (if k ∈ singletonSet i then (1 : ℕ) else 0) =
        (singletonSet i).card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
      simp
    omega
  omega

/-- Cardinality bound on tuples `i : Fin m → Fin N` with `ℓ` singletons:
`#{i | (singletonSet i).card = ℓ} ≤ m ^ m * N ^ ((m + ℓ) / 2)`. -/
private lemma card_singleton_tuples_le {N m : ℕ} (hN : 1 ≤ N) (ℓ : ℕ) :
    (Finset.univ.filter fun i : Fin m → Fin N ↦ (singletonSet i).card = ℓ).card ≤
      m ^ m * N ^ ((m + ℓ) / 2) := by
  classical
  let K := (m + ℓ) / 2
  let compMap : (Fin m → Fin K) × (Fin K → Fin N) → (Fin m → Fin N) :=
    fun fg r ↦ fg.2 (fg.1 r)
  have hsub : (Finset.univ.filter fun i : Fin m → Fin N ↦ (singletonSet i).card = ℓ) ⊆
      Finset.univ.image compMap := by
    intro i hi
    rw [Finset.mem_filter] at hi
    let img := Finset.univ.image i
    have himg_le : img.card ≤ K := by
      have h2 := card_image_le_of_singletonSet i
      have hcard_eq : (singletonSet i).card = ℓ := hi.2
      dsimp only [img, K]; omega
    let e := img.equivFin
    let f : Fin m → Fin K := fun r ↦
      ⟨(e ⟨i r, Finset.mem_image_of_mem i (Finset.mem_univ r)⟩).val,
        lt_of_lt_of_le (e _).isLt himg_le⟩
    let g : Fin K → Fin N := fun j ↦
      if hj : j.val < img.card then (e.symm ⟨j.val, hj⟩).val else ⟨0, hN⟩
    refine Finset.mem_image.mpr ⟨(f, g), Finset.mem_univ _, ?_⟩
    funext r
    dsimp only [compMap, f, g]
    have hlt : (e ⟨i r, Finset.mem_image_of_mem i (Finset.mem_univ r)⟩).val < img.card :=
      (e _).isLt
    simp only [hlt, dite_true]
    have hfin : (⟨(e ⟨i r, Finset.mem_image_of_mem i (Finset.mem_univ r)⟩).val, hlt⟩ :
        Fin img.card) = e ⟨i r, Finset.mem_image_of_mem i (Finset.mem_univ r)⟩ := by
      ext; rfl
    rw [hfin, Equiv.symm_apply_apply]
  let Sℓ := Finset.univ.filter fun i : Fin m → Fin N ↦ (singletonSet i).card = ℓ
  have hcard1 : Sℓ.card ≤ K ^ m * N ^ K := by
    calc Sℓ.card
        ≤ (Finset.univ.image compMap).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset ((Fin m → Fin K) × (Fin K → Fin N))).card :=
          Finset.card_image_le
      _ = K ^ m * N ^ K := by simp [Fintype.card_pi]
  by_cases hne : Sℓ.Nonempty
  · obtain ⟨i, hi⟩ := hne
    rw [Finset.mem_filter] at hi
    have h2 : (singletonSet i).card ≤ (Finset.univ.image i).card :=
      Finset.card_le_card (singletonSet_subset_image i)
    have h3 : (Finset.univ.image i).card ≤ m := by
      simpa [Finset.card_fin] using Finset.card_image_le (f := i) (s := Finset.univ)
    have hK_le : K ≤ m := by dsimp only [K]; omega
    exact hcard1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hK_le m))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    change Sℓ.card ≤ _
    rw [hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Helper: `(l.map f).sum = ∑ q : Fin l.length, f (l.get q)`. -/
private lemma list_map_sum_eq_fin_sum {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).sum = ∑ q : Fin l.length, f (l.get q) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ,
      List.get_eq_getElem]
    congr 1

/-- Helper: `fluctRow ν i` commutes with a finite sum a.e. whenever each summand is integrable. -/
private lemma fluctRow_finset_sum_ae {N : ℕ} {ν : UpperTri N → Measure ℝ}
    [∀ p, IsProbabilityMeasure (ν p)] (i : Fin N) {ι : Type*} (s : Finset ι)
    (f : ι → (UpperTri N → ℝ) → ℂ) (hf : ∀ a ∈ s, Integrable (f a) (Measure.pi ν)) :
    (fun x ↦ fluctRow ν i (fun u ↦ ∑ a ∈ s, f a u) x) =ᵐ[Measure.pi ν]
      fun x ↦ ∑ a ∈ s, fluctRow ν i (f a) x := by
  let νRow : {p : UpperTri N // rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let νRest : {p : UpperTri N // ¬ rowIncident i p} → Measure ℝ := fun p ↦ ν p.val
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) (rowIncident i)
  have hmp0 := measurePreserving_piEquivPiSubtypeProd ν (rowIncident i)
  have hmeas_eq : ((@Measure.pi _ _ (Subtype.fintype (rowIncident i)) _ fun p ↦ ν p.val).prod
        (Measure.pi fun p ↦ ν p.val)) = (Measure.pi νRow).prod (Measure.pi νRest) := by congr!
  have hmp : MeasurePreserving e (Measure.pi ν) ((Measure.pi νRow).prod (Measure.pi νRest)) :=
    hmeas_eq ▸ hmp0
  have hmp2 : MeasurePreserving (fun x ↦ (e x).2) (Measure.pi ν) (Measure.pi νRest) :=
    (MeasureTheory.measurePreserving_snd
      (μ := Measure.pi νRow) (ν := Measure.pi νRest)).comp hmp
  have hreass : ∀ x y, replaceRow i x y = e.symm (y, (e x).2) := fun x y ↦ by
    funext p; rw [replaceRow_def]
    simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
  have hae_one : ∀ a ∈ s, ∀ᵐ x ∂(Measure.pi ν),
      Integrable (fun y ↦ f a (replaceRow i x y)) (Measure.pi νRow) := fun a ha ↦ by
    have hcomp : Integrable ((fun z ↦ f a (e.symm z)) ∘ e) (Measure.pi ν) := by
      simpa only [Function.comp_def, MeasurableEquiv.symm_apply_apply] using hf a ha
    have hfe :
        Integrable (fun z ↦ f a (e.symm z)) ((Measure.pi νRow).prod (Measure.pi νRest)) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mp hcomp
    filter_upwards [hmp2.quasiMeasurePreserving.ae hfe.prod_left_ae] with x hx
    simpa only [← hreass x] using hx
  have hae_all : ∀ᵐ x ∂(Measure.pi ν),
      ∀ a ∈ s, Integrable (fun y ↦ f a (replaceRow i x y)) (Measure.pi νRow) :=
    (ae_ball_iff s.countable_toSet).mpr hae_one
  filter_upwards [hae_all] with x hx
  rw [fluctRow_def, condExpRow_def]
  change (∑ a ∈ s, f a x) -
      ∫ y, (∑ a ∈ s, f a (replaceRow i x y)) ∂(Measure.pi νRow) = _
  rw [integral_finsetSum s hx, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [fluctRow_def, condExpRow_def]

/-- Elementary `b ^ k + δ ^ k ≤ (b + δ) ^ k` for nonnegative reals and `1 ≤ k`. -/
private lemma add_pow_ge_pow_add_pow {b δ : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) {k : ℕ}
    (hk : 1 ≤ k) :
    b ^ k + δ ^ k ≤ (b + δ) ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 := ih hn
      rw [pow_succ, pow_succ, pow_succ]
      nlinarith [pow_nonneg hb n, pow_nonneg hδ n]

/-- Single-factor `L^{2p}` bound for `fluctRow ν i0 (m * M.eval · z)` under `MonomialInv`. -/
private lemma single_factor_moment_le {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ)
    {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (hz_hi : z.im ≤ 10) (hre : |z.re| ≤ (N : ℝ))
    {p : ℕ} (hp : 1 ≤ p) {Ψ : ℝ} (hΨ_nn : 0 ≤ Ψ)
    {Ω : Set (UpperTri N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_diag : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ i : Fin N, i ∉ T →
      (2 / 3 : ℝ) * ‖resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖)
    (hΩ_off : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ a : Fin N, a ∉ T →
      ∀ b : Fin N, b ∉ T → a ≠ b →
        ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z a b‖ ≤
          ‖resolventTransform (semicircleReal 0 1) z‖ * Ψ)
    (hΩ_fluct : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ i : Fin N, i ∉ T →
      ‖resolventTransform (semicircleReal 0 1) z *
        (symmMatrixOfUpper N x i i - schurQuadFluct N x T z i)‖ ≤ Ψ)
    {i0 : Fin N} {S : Finset (Fin N)} (hS_card : S.card ≤ 2 * p)
    {M : JResMonom N} (hM : MonomialInv (4 * p) i0 S M) :
    let m := resolventTransform (semicircleReal 0 1) z
    let f : (UpperTri N → ℝ) → ℂ := fluctRow ν i0 (fun u ↦ m * M.eval u z)
    let e : ℕ := max 1 M.num.length
    let b : ℝ := 4 * (3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e
    let δ : ℝ := fluctAvgFactorTailConst p μ * (N : ℝ) ^ (24 * p + 13) *
      ((Measure.pi ν).real Ωᶜ) ^ ((4 * p : ℝ)⁻¹)
    StronglyMeasurable f ∧
      Integrable (fun u ↦ ‖m * M.eval u z‖ ^ (2 * p)) (Measure.pi ν) ∧
      Integrable (fun x ↦ ‖f x‖ ^ (2 * p)) (Measure.pi ν) ∧
      ∫ x, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν) ≤ (b + δ) ^ (2 * p) := by
  have hprob : ∀ q, IsProbabilityMeasure (ν q) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  rw [monomialInv_def] at hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz_pos : 0 < z.im := (inv_pos.mpr hNpos).trans_le hz_lo
  set m := resolventTransform (semicircleReal 0 1) z
  set g : (UpperTri N → ℝ) → ℂ := fun u ↦ m * M.eval u z
  set f : (UpperTri N → ℝ) → ℂ := fluctRow ν i0 g
  set e : ℕ := max 1 M.num.length
  set b : ℝ := 4 * (3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e
  set q : ℝ := (Measure.pi ν).real Ωᶜ
  set δ : ℝ :=
    fluctAvgFactorTailConst p μ * (N : ℝ) ^ (24 * p + 13) * q ^ ((4 * p : ℝ)⁻¹)
  have hg_cont : Continuous g := continuous_const.mul (M.continuous_eval hz_pos.ne')
  have hg_sm : StronglyMeasurable g := hg_cont.stronglyMeasurable
  have hf_sm : StronglyMeasurable f := stronglyMeasurable_fluctRow i0 hg_sm
  set M0 : ℕ := 8 * p * (4 * p + 2)
  have hM0_pos : 1 ≤ M0 := by dsimp only [M0]; nlinarith
  obtain ⟨hES_int, hES_le⟩ := integral_entrySum_pow_le hN hW hM0_pos
  have hμ0_pos : 0 < μ M0 := by
    rw [isStandardRealWignerFamily_def] at hW
    exact (hW.2.2.2.2 M0 hM0_pos).1
  set U : (UpperTri N → ℝ) → ℝ := fun x ↦
    (13 * (N : ℝ) ^ 2) ^ (4 * p + 2) * entrySum N x ^ (2 * (4 * p + 2))
  have hU_nn : ∀ x, 0 ≤ U x := fun x ↦ by
    have h1 : 0 ≤ entrySum N x := zero_le_one.trans (one_le_entrySum N x)
    dsimp only [U]; positivity
  have hU_cont : Continuous U :=
    continuous_const.mul ((continuous_entrySum N).pow (2 * (4 * p + 2)))
  have hU_pow4p : ∀ x, U x ^ (4 * p) =
      ((13 * (N : ℝ) ^ 2) ^ (4 * p + 2)) ^ (4 * p) * entrySum N x ^ M0 := fun x ↦ by
    dsimp only [U, M0]
    rw [mul_pow]; congr 1; rw [← pow_mul]; congr 1; ring
  have hU4p_int : Integrable (fun x ↦ U x ^ (4 * p)) (Measure.pi ν) := by
    simp_rw [hU_pow4p]; exact hES_int.const_mul _
  have hU2p_int : Integrable (fun x ↦ U x ^ (2 * p)) (Measure.pi ν) := by
    refine ((integrable_const (1 : ℝ)).add hU4p_int).mono'
      ((hU_cont.pow (2 * p)).measurable.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (hU_nn x) (2 * p))]
    dsimp only [Pi.add_apply]
    have hsq : U x ^ (4 * p) = (U x ^ (2 * p)) ^ 2 := by rw [← pow_mul]; congr 1; ring
    rw [hsq]; nlinarith [sq_nonneg (U x ^ (2 * p) - 1)]
  have hU_tail : (4 : ℝ) ^ (2 * p) * Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) *
      Real.sqrt q ≤ δ ^ (2 * p) := by
    set KU : ℝ := (13 : ℝ) ^ (4 * p * (4 * p + 2)) * (2 : ℝ) ^ (M0 + 1) * (1 + μ M0)
    have hKU_nn : 0 ≤ KU := by dsimp only [KU]; positivity
    have hIntU_le : ∫ x, U x ^ (4 * p) ∂(Measure.pi ν) ≤
        KU * ((N : ℝ) ^ (12 * p * (4 * p + 2) + 1)) ^ 2 := by
      simp_rw [hU_pow4p]
      rw [integral_const_mul]
      calc ((13 * (N : ℝ) ^ 2) ^ (4 * p + 2)) ^ (4 * p) *
              ∫ x, entrySum N x ^ M0 ∂(Measure.pi ν)
          ≤ ((13 * (N : ℝ) ^ 2) ^ (4 * p + 2)) ^ (4 * p) *
              ((2 * (N : ℝ) ^ 2) ^ (M0 + 1) * (1 + μ M0)) :=
            mul_le_mul_of_nonneg_left hES_le (by positivity)
        _ = KU * ((N : ℝ) ^ (12 * p * (4 * p + 2) + 1)) ^ 2 := by
            dsimp only [KU, M0]
            rw [← pow_mul, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
            have hexp : 2 * ((4 * p + 2) * (4 * p)) + 2 * (8 * p * (4 * p + 2) + 1) =
                (12 * p * (4 * p + 2) + 1) * 2 := by ring
            calc (13 : ℝ) ^ ((4 * p + 2) * (4 * p)) * (N : ℝ) ^ (2 * ((4 * p + 2) * (4 * p))) *
                    ((2 : ℝ) ^ (8 * p * (4 * p + 2) + 1) *
                      (N : ℝ) ^ (2 * (8 * p * (4 * p + 2) + 1)) * (1 + μ (8 * p * (4 * p + 2))))
                = (13 : ℝ) ^ (4 * p * (4 * p + 2)) * (2 : ℝ) ^ (8 * p * (4 * p + 2) + 1) *
                    (1 + μ (8 * p * (4 * p + 2))) *
                    ((N : ℝ) ^ (2 * ((4 * p + 2) * (4 * p))) *
                      (N : ℝ) ^ (2 * (8 * p * (4 * p + 2) + 1))) := by
                  rw [mul_comm (4 * p + 2) (4 * p)]; ring
              _ = (13 : ℝ) ^ (4 * p * (4 * p + 2)) * (2 : ℝ) ^ (8 * p * (4 * p + 2) + 1) *
                    (1 + μ (8 * p * (4 * p + 2))) *
                    (N : ℝ) ^ ((12 * p * (4 * p + 2) + 1) * 2) := by
                  rw [← pow_add, hexp]
    have hsqrtU : Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) ≤
        (1 + KU) * (N : ℝ) ^ (12 * p * (4 * p + 2) + 1) := by
      have h1 := Real.sqrt_le_sqrt hIntU_le
      rw [Real.sqrt_mul hKU_nn, Real.sqrt_sq (by positivity)] at h1
      have h2 : Real.sqrt KU ≤ 1 + KU := by
        rw [Real.sqrt_le_left (by linarith)]; nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    have hNpow :
        (N : ℝ) ^ (12 * p * (4 * p + 2) + 1) ≤ ((N : ℝ) ^ (24 * p + 13)) ^ (2 * p) := by
      rw [← pow_mul]
      refine pow_le_pow_right₀ hN1 ?_
      nlinarith
    have hKU_pow : 1 + KU ≤ (1 + KU) ^ (2 * p) := by
      calc 1 + KU = (1 + KU) ^ 1 := (pow_one _).symm
        _ ≤ (1 + KU) ^ (2 * p) := pow_le_pow_right₀ (by linarith) (by omega)
    have hq_nn : 0 ≤ q := measureReal_nonneg
    have hq_pow : (q ^ ((4 * p : ℝ)⁻¹)) ^ (2 * p) = Real.sqrt q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_nn, Real.sqrt_eq_rpow]
      congr 1
      have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr hp).ne'
      push_cast; field_simp [hp_ne]; ring
    have hδ_pow : δ ^ (2 * p) = (4 : ℝ) ^ (2 * p) * (1 + KU) ^ (2 * p) *
        ((N : ℝ) ^ (24 * p + 13)) ^ (2 * p) * Real.sqrt q := by
      dsimp only [δ, fluctAvgFactorTailConst, KU, M0]
      rw [mul_pow, mul_pow, mul_pow, hq_pow]
    rw [hδ_pow]
    have h1 : Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) ≤
        (1 + KU) ^ (2 * p) * ((N : ℝ) ^ (24 * p + 13)) ^ (2 * p) :=
      hsqrtU.trans (mul_le_mul hKU_pow hNpow (by positivity) (by positivity))
    calc (4 : ℝ) ^ (2 * p) * Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) * Real.sqrt q
        ≤ (4 : ℝ) ^ (2 * p) * ((1 + KU) ^ (2 * p) * ((N : ℝ) ^ (24 * p + 13)) ^ (2 * p)) *
            Real.sqrt q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity))
            (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hg_dom : ∀ x, ‖g x‖ ≤ U x := fun x ↦
    M.norm_mul_eval_le_entrySum hN x hz_lo hz_hi hre hM.2.1
  have hg_int : Integrable (fun u ↦ ‖g u‖ ^ (2 * p)) (Measure.pi ν) := by
    refine hU2p_int.mono' (hg_sm.norm.pow (2 * p)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hg_dom x) (2 * p)
  have hb_nn : 0 ≤ b := by dsimp only [b]; positivity
  have hδ_nn : 0 ≤ δ := by
    dsimp only [δ, fluctAvgFactorTailConst, M0]
    have hq_nn : 0 ≤ q := measureReal_nonneg
    positivity
  have hΩ_le1 : (Measure.pi ν).real Ω ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  obtain ⟨hf_int, hfl_bound⟩ :=
    integral_norm_fluctRow_pow_le i0 (by omega : 1 ≤ 2 * p) hg_sm hg_int
  refine ⟨hf_sm, hg_int, hf_int, ?_⟩
  rcases Nat.eq_zero_or_pos M.num.length with hlen0 | hlen_pos
  · have hmid : M.sign = 1 ∧ ∃ T : Finset (Fin N), T ⊆ S ∧ ∃ hc : i0 ∉ T,
        M.den = [⟨i0, T, hc⟩] := by
      rcases hM.2.2 with hcap | ⟨_, _, hsg, T, hT, hc, hden⟩ | hpos
      · omega
      · exact ⟨hsg, T, hT, hc, hden⟩
      · omega
    obtain ⟨hsg, T, hTS, hc, hden⟩ := hmid
    have hnum_nil : M.num = [] := List.eq_nil_of_length_eq_zero hlen0
    have hMeval : ∀ u, M.eval u z = (Matrix.jMinRes (symmMatrixOfUpper N u) T z i0 i0)⁻¹ :=
      fun u ↦ JResMonom.eval_of_singleton_den hsg hnum_nil hden u z
    have hf_eq : ∀ x, f x = m * (symmMatrixOfUpper N x i0 i0 - schurQuadFluct N x T z i0) :=
      fun x ↦ by
        dsimp only [f, g]
        simp_rw [hMeval]
        rw [fluctRow_const_mul, fluctRow_inv_minorRes_diag_eq hW hz_pos.ne' hc x]
    have hT_card : T.card ≤ 2 * p := (Finset.card_le_card hTS).trans hS_card
    have hf_good : ∀ x ∈ Ω, ‖f x‖ ^ (2 * p) ≤ b ^ (2 * p) := fun x hx ↦ by
      rw [hf_eq x]
      have h1 : ‖m * (symmMatrixOfUpper N x i0 i0 - schurQuadFluct N x T z i0)‖ ≤ Ψ :=
        hΩ_fluct x hx T hT_card i0 hc
      have hΨb : Ψ ≤ b := by
        have he1 : e = 1 := by dsimp only [e]; omega
        dsimp only [b]; rw [he1]; norm_num; linarith
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans hΨb) (2 * p)
    have hf_bad : ∀ x, ‖f x‖ ^ (2 * p) ≤ U x ^ (2 * p) := fun x ↦ by
      rw [hf_eq x, norm_mul]
      have hm1 : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz_pos
      have hfl := norm_diag_sub_schurQuadFluct_le_entrySum hN x T hz_lo i0
      have hS1 : 1 ≤ entrySum N x := one_le_entrySum N x
      have hle :
          ‖m‖ * ‖symmMatrixOfUpper N x i0 i0 - schurQuadFluct N x T z i0‖ ≤ U x := by
        have h1 : ‖m‖ * ‖symmMatrixOfUpper N x i0 i0 - schurQuadFluct N x T z i0‖ ≤
            3 * (N : ℝ) * entrySum N x ^ 2 := by
          calc ‖m‖ * ‖symmMatrixOfUpper N x i0 i0 - schurQuadFluct N x T z i0‖
              ≤ 1 * (3 * (N : ℝ) * entrySum N x ^ 2) :=
                mul_le_mul hm1 hfl (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
        have hN2 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have h13 : 3 * (N : ℝ) ≤ (13 * (N : ℝ) ^ 2) ^ (4 * p + 2) := by
          have hbase : 1 ≤ 13 * (N : ℝ) ^ 2 := by nlinarith
          calc 3 * (N : ℝ) ≤ 13 * (N : ℝ) ^ 2 := by nlinarith
            _ = (13 * (N : ℝ) ^ 2) ^ 1 := (pow_one _).symm
            _ ≤ (13 * (N : ℝ) ^ 2) ^ (4 * p + 2) := pow_le_pow_right₀ hbase (by omega)
        have hES2 : entrySum N x ^ 2 ≤ entrySum N x ^ (2 * (4 * p + 2)) :=
          pow_le_pow_right₀ hS1 (by omega)
        exact h1.trans (mul_le_mul h13 hES2 (by positivity) (by positivity))
      exact pow_le_pow_left₀ (by positivity) hle (2 * p)
    have hsplit : ∫ x, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν) =
        (∫ x in Ω, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν)) +
          ∫ x in Ωᶜ, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν) :=
      (integral_add_compl hΩ_meas hf_int).symm
    have hpart1 : ∫ x in Ω, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν) ≤ b ^ (2 * p) := by
      calc ∫ x in Ω, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν)
          ≤ ∫ _x in Ω, b ^ (2 * p) ∂(Measure.pi ν) :=
            setIntegral_mono_on hf_int.integrableOn
              (integrable_const _).integrableOn hΩ_meas hf_good
        _ = (Measure.pi ν).real Ω * b ^ (2 * p) := by simp
        _ ≤ 1 * b ^ (2 * p) := mul_le_mul_of_nonneg_right hΩ_le1 (by positivity)
        _ = b ^ (2 * p) := one_mul _
    have hpart2 : ∫ x in Ωᶜ, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν) ≤ δ ^ (2 * p) := by
      have h1 : ∫ x in Ωᶜ, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
          ∫ x in Ωᶜ, U x ^ (2 * p) ∂(Measure.pi ν) :=
        setIntegral_mono_on hf_int.integrableOn hU2p_int.integrableOn hΩ_meas.compl
          fun x _ ↦ hf_bad x
      have h2 := integral_set_le_sqrt_mul_sqrt (μ := Measure.pi ν) hΩ_meas.compl
        (g := fun x ↦ U x ^ (2 * p)) (fun x ↦ pow_nonneg (hU_nn x) (2 * p))
        (hU_cont.pow (2 * p)).stronglyMeasurable
        (by simpa only [← pow_mul, show 2 * p * 2 = 4 * p by ring] using hU4p_int)
      simp only [← pow_mul, show 2 * p * 2 = 4 * p by ring] at h2
      have h4ge : (1 : ℝ) ≤ (4 : ℝ) ^ (2 * p) := one_le_pow₀ (by norm_num)
      have h3 :
          Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) * Real.sqrt q ≤ δ ^ (2 * p) := by
        have hmul_le :
            1 * (Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) * Real.sqrt q) ≤
              (4 : ℝ) ^ (2 * p) *
                (Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) * Real.sqrt q) :=
          mul_le_mul_of_nonneg_right h4ge
            (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        linarith
      exact (h1.trans h2).trans h3
    rw [hsplit]
    exact (add_le_add hpart1 hpart2).trans (add_pow_ge_pow_add_pow hb_nn hδ_nn (by omega))
  · have he_eq : e = M.num.length := by dsimp only [e]; omega
    have h2p_le : (2 : ℝ) ^ (2 * p + 1) ≤ (4 : ℝ) ^ (2 * p) := by
      have h4 : (4 : ℝ) ^ (2 * p) = (2 : ℝ) ^ (4 * p) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]; ring
      rw [h4]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hMind := (JResMonom.indicesIn_def M i0 S).mp hM.1
    have hcard_n : ∀ en ∈ M.num, en.T.card ≤ 2 * p := fun en hen ↦
      (Finset.card_le_card (hMind.1 en hen).2.2).trans hS_card
    have hcard_d : ∀ dn ∈ M.den, dn.T.card ≤ 2 * p := fun dn hdn ↦
      (Finset.card_le_card (hMind.2 dn hdn).2).trans hS_card
    have hg_good : ∀ x ∈ Ω, ‖g x‖ ^ (2 * p) ≤
        ((3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e) ^ (2 * p) := fun x hx ↦ by
      have h1 := M.norm_mul_eval_le_good hz_pos hΨ_nn hcard_n hcard_d
        (hΩ_diag x hx) (hΩ_off x hx)
      rw [← he_eq] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 (2 * p)
    have hsplit : ∫ x, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν) =
        (∫ x in Ω, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν)) +
          ∫ x in Ωᶜ, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν) :=
      (integral_add_compl hΩ_meas hg_int).symm
    have hpart1 : ∫ x in Ω, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
        ((3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e) ^ (2 * p) := by
      calc ∫ x in Ω, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν)
          ≤ ∫ _x in Ω, ((3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e) ^ (2 * p) ∂(Measure.pi ν) :=
            setIntegral_mono_on hg_int.integrableOn
              (integrable_const _).integrableOn hΩ_meas hg_good
        _ = (Measure.pi ν).real Ω * ((3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e) ^ (2 * p) := by simp
        _ ≤ 1 * ((3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e) ^ (2 * p) :=
            mul_le_mul_of_nonneg_right hΩ_le1 (by positivity)
        _ = _ := one_mul _
    have hpart2 : ∫ x in Ωᶜ, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
        Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) * Real.sqrt q := by
      have h1 : ∫ x in Ωᶜ, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
          ∫ x in Ωᶜ, U x ^ (2 * p) ∂(Measure.pi ν) :=
        setIntegral_mono_on hg_int.integrableOn hU2p_int.integrableOn hΩ_meas.compl
          fun x _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hg_dom x) (2 * p)
      have h2 := integral_set_le_sqrt_mul_sqrt (μ := Measure.pi ν) hΩ_meas.compl
        (g := fun x ↦ U x ^ (2 * p)) (fun x ↦ pow_nonneg (hU_nn x) (2 * p))
        (hU_cont.pow (2 * p)).stronglyMeasurable
        (by simpa only [← pow_mul, show 2 * p * 2 = 4 * p by ring] using hU4p_int)
      simp only [← pow_mul, show 2 * p * 2 = 4 * p by ring] at h2
      exact h1.trans h2
    have hb_eq :
        (4 : ℝ) ^ (2 * p) * ((3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e) ^ (2 * p) = b ^ (2 * p) := by
      dsimp only [b]; rw [← mul_pow]; congr 1; ring
    calc ∫ x, ‖f x‖ ^ (2 * p) ∂(Measure.pi ν)
        ≤ (2 : ℝ) ^ (2 * p + 1) * ∫ x, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν) := hfl_bound
      _ ≤ (4 : ℝ) ^ (2 * p) * ∫ x, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν) :=
          mul_le_mul_of_nonneg_right h2p_le (integral_nonneg fun x ↦ by positivity)
      _ = (4 : ℝ) ^ (2 * p) * ((∫ x in Ω, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν)) +
            ∫ x in Ωᶜ, ‖g x‖ ^ (2 * p) ∂(Measure.pi ν)) := by rw [hsplit]
      _ ≤ (4 : ℝ) ^ (2 * p) * (((3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e) ^ (2 * p) +
            Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) * Real.sqrt q) :=
          mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)
      _ = b ^ (2 * p) + (4 : ℝ) ^ (2 * p) *
            Real.sqrt (∫ x, U x ^ (4 * p) ∂(Measure.pi ν)) * Real.sqrt q := by
          rw [mul_add, hb_eq, mul_assoc]
      _ ≤ b ^ (2 * p) + δ ^ (2 * p) := add_le_add_right hU_tail _
      _ ≤ (b + δ) ^ (2 * p) := add_pow_ge_pow_add_pow hb_nn hδ_nn (by omega)

/-- Complex expansion `((‖c‖ ^ (2 * p) : ℝ) : ℂ) = ∏ r, conjIf (p ≤ r) c`. -/
private lemma complex_norm_pow_two_mul_eq_prod_conjIf (p : ℕ) (c : ℂ) :
    ((‖c‖ ^ (2 * p) : ℝ) : ℂ) = ∏ r : Fin (2 * p), conjIf (decide (p ≤ r.val)) c := by
  have h1 : ((‖c‖ ^ (2 * p) : ℝ) : ℂ) = (conj c) ^ p * c ^ p := by
    have hsq : ((‖c‖ ^ 2 : ℝ) : ℂ) = conj c * c := by
      rw [mul_comm, Complex.mul_conj, ← Complex.normSq_eq_norm_sq]
    rw [pow_mul, Complex.ofReal_pow, hsq, mul_pow]
  rw [h1,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun r : Fin (2 * p) ↦ p ≤ r.val)]
  have hcard1 : (Finset.univ.filter fun r : Fin (2 * p) ↦ p ≤ r.val).card = p := by
    refine (Finset.card_bij (fun (r : Fin (2 * p)) _ ↦ (⟨r.val - p, by omega⟩ : Fin p))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin p)
    · intro a ha b hb hEq
      rw [Finset.mem_filter] at ha hb
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      ext; omega
    · intro j _
      exact ⟨⟨j.val + p, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by ext; dsimp only; omega⟩
  have hcard2 : (Finset.univ.filter fun r : Fin (2 * p) ↦ ¬ p ≤ r.val).card = p := by
    refine (Finset.card_bij
      (fun (r : Fin (2 * p)) hr ↦ (⟨r.val, by have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin p))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (Finset.card_fin p)
    · intro a _ b _ hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      ext; exact hval
    · intro j _
      exact ⟨⟨j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩,
        by ext; rfl⟩
  congr 1
  · have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ p ≤ r.val),
        conjIf (decide (p ≤ r.val)) c = conj c := fun r hr ↦ by
      rw [Finset.mem_filter] at hr; simp [conjIf, hr.2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard1]
  · have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin (2 * p) ↦ ¬ p ≤ r.val),
        conjIf (decide (p ≤ r.val)) c = c := fun r hr ↦ by
      rw [Finset.mem_filter] at hr; simp [conjIf, hr.2]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, hcard2]

/-- Helper: `L^1` integrability from `L^{2p}` integrability on a probability space. -/
private lemma integrable_of_integrable_norm_pow {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℂ} {m : ℕ} (hm : 1 ≤ m) (hf : StronglyMeasurable f)
    (hint : Integrable (fun x ↦ ‖f x‖ ^ m) μ) : Integrable f μ := by
  refine ((integrable_const (1 : ℝ)).add hint).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  by_cases h1 : ‖f x‖ ≤ 1
  · linarith [pow_nonneg (norm_nonneg (f x)) m]
  · push Not at h1
    have hle : ‖f x‖ ≤ ‖f x‖ ^ m := by
      calc ‖f x‖ = ‖f x‖ ^ 1 := (pow_one _).symm
        _ ≤ ‖f x‖ ^ m := pow_le_pow_right₀ h1.le hm
    linarith

/-- Helper: `((N : ℝ) ^ (2 * p))⁻¹ * N ^ ((2 * p + ℓ) / 2) ≤ (√N)⁻¹ ^ (2 * p - ℓ)`. -/
private lemma inv_pow_mul_pow_half_le_inv_sqrt_pow {N p ℓ : ℕ} (hN : 1 ≤ N)
    (hℓ : ℓ ≤ 2 * p) :
    ((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ ((2 * p + ℓ) / 2) ≤
      ((Real.sqrt (N : ℝ))⁻¹) ^ (2 * p - ℓ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set a : ℕ := (2 * p + ℓ) / 2
  set d : ℕ := 2 * p - ℓ
  have h2ad : 2 * a + d ≤ 4 * p := by dsimp only [a, d]; omega
  have hsq :
      (((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ a) ^ 2 ≤ (((Real.sqrt (N : ℝ))⁻¹) ^ d) ^ 2 := by
    have hlhs : (((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ a) ^ 2 =
        (N : ℝ) ^ (2 * a) / (N : ℝ) ^ (4 * p) := by
      rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, div_eq_inv_mul]
      congr 2 <;> ring
    have hrhs : (((Real.sqrt (N : ℝ))⁻¹) ^ d) ^ 2 = 1 / (N : ℝ) ^ d := by
      rw [← pow_mul, mul_comm d 2, pow_mul, inv_pow, Real.sq_sqrt hNpos.le, inv_pow, one_div]
    rw [hlhs, hrhs, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hN1 h2ad
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1

/-- **High-moment fluctuation averaging for real symmetric Wigner ensembles**:
for every `1 ≤ p` and spectral point `z` with `N⁻¹ ≤ z.im ≤ 10`, `|z.re| ≤ N`, given a
measurable good event `Ω` on which all minor resolvents of order `≤ 2p` satisfy diagonal lower
bound `(2/3) ‖m‖`, off-diagonal upper bound `‖m‖ * Ψ`, and Schur-fluctuation bound `Ψ` with
`N⁻¹/² ≤ Ψ ≤ 1`,
`E[‖m_sc(z) * N⁻¹ ∑_i rowFluct_i‖^(2p)] ≤ C_main(p) * Ψ^(4p) + C_tail * N^{E(p)} * P(Ωᶜ)^{1/(4p)}`.
-/
theorem fluctuation_averaging_real_wigner {N : ℕ} (hN : 1 ≤ N)
    {ν : UpperTri N → Measure ℝ} {c₂ : ℝ} {μ : ℕ → ℝ}
    (hW : IsStandardRealWignerFamily N ν c₂ μ)
    {z : ℂ} (hz_lo : (N : ℝ)⁻¹ ≤ z.im) (hz_hi : z.im ≤ 10) (hre : |z.re| ≤ (N : ℝ))
    {p : ℕ} (hp : 1 ≤ p) {Ψ : ℝ}
    (hΨ_lo : (Real.sqrt (N : ℝ))⁻¹ ≤ Ψ) (hΨ_hi : Ψ ≤ 1)
    {Ω : Set (UpperTri N → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (hΩ_diag : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ i : Fin N, i ∉ T →
      (2 / 3 : ℝ) * ‖resolventTransform (semicircleReal 0 1) z‖ ≤
        ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z i i‖)
    (hΩ_off : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ a : Fin N, a ∉ T →
      ∀ b : Fin N, b ∉ T → a ≠ b →
        ‖Matrix.jMinRes (symmMatrixOfUpper N x) T z a b‖ ≤
          ‖resolventTransform (semicircleReal 0 1) z‖ * Ψ)
    (hΩ_fluct : ∀ x ∈ Ω, ∀ T : Finset (Fin N), T.card ≤ 2 * p → ∀ i : Fin N, i ∉ T →
      ‖resolventTransform (semicircleReal 0 1) z *
        (symmMatrixOfUpper N x i i - schurQuadFluct N x T z i)‖ ≤ Ψ) :
    ∫ x, ‖resolventTransform (semicircleReal 0 1) z *
        ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ^ (2 * p) ∂(Measure.pi ν) ≤
      fluctAvgMainConst p * Ψ ^ (4 * p) +
        fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p) *
          ((Measure.pi ν).real Ωᶜ) ^ ((4 * p : ℝ)⁻¹) := by
  have hprob : ∀ q, IsProbabilityMeasure (ν q) := by
    rw [isStandardRealWignerFamily_def] at hW; exact hW.1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hz_pos : 0 < z.im := (inv_pos.mpr hNpos).trans_le hz_lo
  have hΨ_nn : 0 ≤ Ψ := (by positivity : (0 : ℝ) ≤ (Real.sqrt (N : ℝ))⁻¹).trans hΨ_lo
  have h2p_pos : 1 ≤ 2 * p := by omega
  set m := resolventTransform (semicircleReal 0 1) z
  set q : ℝ := (Measure.pi ν).real Ωᶜ
  have hq_nn : 0 ≤ q := measureReal_nonneg
  have hq_le1 : q ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  set K_tail : ℝ := fluctAvgFactorTailConst p μ
  have hμ0_pos : 0 < μ (8 * p * (4 * p + 2)) := by
    rw [isStandardRealWignerFamily_def] at hW
    exact (hW.2.2.2.2 (8 * p * (4 * p + 2)) (by nlinarith)).1
  have hK_nn : 0 ≤ K_tail := by dsimp only [K_tail, fluctAvgFactorTailConst]; positivity
  set δ : ℝ := K_tail * (N : ℝ) ^ (24 * p + 13) * q ^ ((4 * p : ℝ)⁻¹)
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
  set B0 : ℝ := 4 * (3 / 2 : ℝ) ^ (4 * p + 2)
  have hB0_nn : 0 ≤ B0 := by dsimp only [B0]; positivity
  set tailOne : ℝ := (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * (2 * p : ℝ) * (B0 + K_tail) ^ (2 * p) *
    (N : ℝ) ^ (fluctAvgTailExp p) * q ^ ((4 * p : ℝ)⁻¹)
  have htailOne_nn : 0 ≤ tailOne := by dsimp only [tailOne]; positivity
  have htail_step : (2 * p : ℝ) * (B0 + δ) ^ (2 * p - 1) * δ ≤
      (2 * p : ℝ) * (B0 + K_tail) ^ (2 * p) * (N : ℝ) ^ (fluctAvgTailExp p) *
        q ^ ((4 * p : ℝ)⁻¹) := by
    have hq_rpow_le1 : q ^ ((4 * p : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one hq_nn hq_le1 (by positivity)
    have hNpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (24 * p + 13) := one_le_pow₀ hN1
    have hBδ : B0 + δ ≤ (B0 + K_tail) * (N : ℝ) ^ (24 * p + 13) := by
      have h1 : B0 ≤ B0 * (N : ℝ) ^ (24 * p + 13) := by nlinarith
      have h2 : δ ≤ K_tail * (N : ℝ) ^ (24 * p + 13) := by
        dsimp only [δ]
        have h3 : K_tail * (N : ℝ) ^ (24 * p + 13) * q ^ ((4 * p : ℝ)⁻¹) ≤
            K_tail * (N : ℝ) ^ (24 * p + 13) * 1 :=
          mul_le_mul_of_nonneg_left hq_rpow_le1 (by positivity)
        linarith
      linarith
    have hpow_le : (B0 + δ) ^ (2 * p - 1) ≤
        (B0 + K_tail) ^ (2 * p - 1) * ((N : ℝ) ^ (24 * p + 13)) ^ (2 * p - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hBδ (2 * p - 1)
    have hmul : (B0 + δ) ^ (2 * p - 1) * δ ≤
        (B0 + K_tail) ^ (2 * p) * (N : ℝ) ^ (fluctAvgTailExp p) * q ^ ((4 * p : ℝ)⁻¹) := by
      have hBK : (B0 + K_tail) ^ (2 * p - 1) * K_tail ≤ (B0 + K_tail) ^ (2 * p) := by
        calc (B0 + K_tail) ^ (2 * p - 1) * K_tail
            ≤ (B0 + K_tail) ^ (2 * p - 1) * (B0 + K_tail) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (B0 + K_tail) ^ (2 * p) := by
              rw [← pow_succ, Nat.sub_add_cancel h2p_pos]
      have hNexp : ((N : ℝ) ^ (24 * p + 13)) ^ (2 * p - 1) * (N : ℝ) ^ (24 * p + 13) =
          (N : ℝ) ^ (fluctAvgTailExp p) := by
        rw [← pow_succ, Nat.sub_add_cancel h2p_pos, ← pow_mul, fluctAvgTailExp_def, mul_comm]
      calc (B0 + δ) ^ (2 * p - 1) * δ
          ≤ ((B0 + K_tail) ^ (2 * p - 1) * ((N : ℝ) ^ (24 * p + 13)) ^ (2 * p - 1)) *
              (K_tail * (N : ℝ) ^ (24 * p + 13) * q ^ ((4 * p : ℝ)⁻¹)) :=
            mul_le_mul_of_nonneg_right hpow_le hδ_nn
        _ = ((B0 + K_tail) ^ (2 * p - 1) * K_tail) *
              (((N : ℝ) ^ (24 * p + 13)) ^ (2 * p - 1) * (N : ℝ) ^ (24 * p + 13)) *
              q ^ ((4 * p : ℝ)⁻¹) := by ring
        _ ≤ (B0 + K_tail) ^ (2 * p) * (N : ℝ) ^ (fluctAvgTailExp p) *
              q ^ ((4 * p : ℝ)⁻¹) := by
            rw [hNexp]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hBK (by positivity)) (by positivity)
    calc (2 * p : ℝ) * (B0 + δ) ^ (2 * p - 1) * δ
        = (2 * p : ℝ) * ((B0 + δ) ^ (2 * p - 1) * δ) := by ring
      _ ≤ (2 * p : ℝ) * ((B0 + K_tail) ^ (2 * p) * (N : ℝ) ^ (fluctAvgTailExp p) *
            q ^ ((4 * p : ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  set Z : Fin N → (UpperTri N → ℝ) → ℂ := fun i x ↦ m * jeRowFluct N x z i
  set sgnBool : Fin (2 * p) → Bool := fun r ↦ decide (p ≤ r.val)
  have htuple : ∀ idx : Fin (2 * p) → Fin N,
      Integrable (fun x ↦ ∏ r : Fin (2 * p), conjIf (sgnBool r) (Z (idx r) x))
        (Measure.pi ν) ∧
      ‖∫ x, (∏ r : Fin (2 * p), conjIf (sgnBool r) (Z (idx r) x)) ∂(Measure.pi ν)‖ ≤
        (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
          Ψ ^ (2 * p + (singletonSet idx).card) + tailOne := by
    intro idx
    set L : Finset (Fin N) := singletonSet idx
    have hL_le : L.card ≤ 2 * p :=
      (Finset.card_le_card (singletonSet_subset_image idx)).trans
        (by simpa [Finset.card_fin] using Finset.card_image_le (f := idx) (s := Finset.univ))
    let S : Fin (2 * p) → Finset (Fin N) := fun r ↦ L.erase (idx r)
    have hS_not : ∀ r, idx r ∉ S r := fun r ↦ Finset.notMem_erase (idx r) L
    have hS_card : ∀ r, (S r).card ≤ 2 * p := fun r ↦ (Finset.card_erase_le).trans hL_le
    let ms : Fin (2 * p) → List (JResMonom N) := fun r ↦ expandFromInit (4 * p) (idx r) (S r)
    have hms_spec : ∀ r, (ms r).length ≤ (8 * p + 2) ^ (S r).card ∧
        (∀ M ∈ ms r, MonomialInv (4 * p) (idx r) (S r) M) ∧
        (∀ u, (Matrix.jMinRes (symmMatrixOfUpper N u) ∅ z (idx r) (idx r))⁻¹ =
          ((ms r).map fun M ↦ M.eval u z).sum) := fun r ↦ by
      have hs := expandFromInit_spec (4 * p) (hS_not r)
      refine ⟨?_, hs.2.1, fun u ↦ hs.2.2 u hz_pos.ne'⟩
      simpa [show 2 * (4 * p) + 2 = 8 * p + 2 by ring] using hs.1
    let g_fac : ∀ r : Fin (2 * p), Fin (ms r).length → (UpperTri N → ℝ) → ℂ :=
      fun r j u ↦ m * ((ms r).get j).eval u z
    let F : ∀ r : Fin (2 * p), Fin (ms r).length → (UpperTri N → ℝ) → ℂ :=
      fun r j x ↦ conjIf (sgnBool r) (fluctRow ν (idx r) (g_fac r j) x)
    have hsf : ∀ (r : Fin (2 * p)) (j : Fin (ms r).length),
        let M := (ms r).get j
        let e := max 1 M.num.length
        let b := 4 * (3 / 2 : ℝ) ^ (e + 1) * Ψ ^ e
        StronglyMeasurable (fluctRow ν (idx r) (g_fac r j)) ∧
        Integrable (fun u ↦ ‖g_fac r j u‖ ^ (2 * p)) (Measure.pi ν) ∧
        Integrable (fun x ↦ ‖fluctRow ν (idx r) (g_fac r j) x‖ ^ (2 * p)) (Measure.pi ν) ∧
        ∫ x, ‖fluctRow ν (idx r) (g_fac r j) x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
          (b + δ) ^ (2 * p) :=
      fun r j ↦ single_factor_moment_le hN hW hz_lo hz_hi hre hp hΨ_nn
        hΩ_meas hΩ_diag hΩ_off hΩ_fluct (hS_card r) ((hms_spec r).2.1 _ (List.get_mem _ j))
    have hF_sm : ∀ (r : Fin (2 * p)) (j : Fin (ms r).length), StronglyMeasurable (F r j) :=
      fun r j ↦ (continuous_conjIf (sgnBool r)).comp_stronglyMeasurable (hsf r j).1
    have hF_norm : ∀ (r : Fin (2 * p)) (j : Fin (ms r).length) (x : UpperTri N → ℝ),
        ‖F r j x‖ = ‖fluctRow ν (idx r) (g_fac r j) x‖ := fun r j x ↦ norm_conjIf _ _
    have hZ_ae : ∀ r : Fin (2 * p),
        (fun x ↦ conjIf (sgnBool r) (Z (idx r) x)) =ᵐ[Measure.pi ν]
          fun x ↦ ∑ j : Fin (ms r).length, F r j x := fun r ↦ by
      have hg_int1 : ∀ j ∈ (Finset.univ : Finset (Fin (ms r).length)),
          Integrable (g_fac r j) (Measure.pi ν) := fun j _ ↦
        integrable_of_integrable_norm_pow h2p_pos
          (continuous_const.mul (((ms r).get j).continuous_eval hz_pos.ne')).stronglyMeasurable
          (hsf r j).2.1
      have hsum_ae := fluctRow_finset_sum_ae (ν := ν) (idx r) Finset.univ (g_fac r) hg_int1
      filter_upwards [hsum_ae] with x hx
      have hZx : Z (idx r) x =
          fluctRow ν (idx r) (fun u ↦ ∑ j : Fin (ms r).length, g_fac r j u) x := by
        dsimp only [Z]
        rw [rowFluct_eq_fluctRow_inv_diag hW hz_pos.ne' (idx r) x, ← fluctRow_const_mul]
        congr 1
        funext u
        rw [(hms_spec r).2.2 u, list_map_sum_eq_fin_sum, Finset.mul_sum]
      rw [hZx, hx, conjIf_sum]
    have hprod_ae :
        (fun x ↦ ∏ r : Fin (2 * p), conjIf (sgnBool r) (Z (idx r) x)) =ᵐ[Measure.pi ν]
          fun x ↦ ∑ τ : (∀ r : Fin (2 * p), Fin (ms r).length),
            ∏ r : Fin (2 * p), F r (τ r) x := by
      filter_upwards [ae_all_iff.mpr hZ_ae] with x hx
      have h1 : ∏ r : Fin (2 * p), conjIf (sgnBool r) (Z (idx r) x) =
          ∏ r : Fin (2 * p), ∑ j : Fin (ms r).length, F r j x :=
        Finset.prod_congr rfl fun r _ ↦ hx r
      rw [h1, Fintype.prod_sum]
    have hτ_bound : ∀ τ : (∀ r : Fin (2 * p), Fin (ms r).length),
        Integrable (fun x ↦ ∏ r : Fin (2 * p), F r (τ r) x) (Measure.pi ν) ∧
        ‖∫ x, (∏ r : Fin (2 * p), F r (τ r) x) ∂(Measure.pi ν)‖ ≤
          B0 ^ (2 * p) * Ψ ^ (2 * p + L.card) +
            (2 * p : ℝ) * (B0 + K_tail) ^ (2 * p) * (N : ℝ) ^ (fluctAvgTailExp p) *
              q ^ ((4 * p : ℝ)⁻¹) := by
      intro τ
      let e : Fin (2 * p) → ℕ := fun r ↦ max 1 ((ms r).get (τ r)).num.length
      let b : Fin (2 * p) → ℝ := fun r ↦ 4 * (3 / 2 : ℝ) ^ (e r + 1) * Ψ ^ e r
      have hb_nn : ∀ r, 0 ≤ b r := fun r ↦ by dsimp only [b]; positivity
      have he_le : ∀ r, e r ≤ 4 * p + 1 := fun r ↦ by
        have hM := (monomialInv_def (4 * p) (idx r) (S r) _).mp
          ((hms_spec r).2.1 _ (List.get_mem _ (τ r)))
        dsimp only [e]; omega
      have hb_le : ∀ r, b r ≤ B0 := fun r ↦ by
        dsimp only [b, B0]
        have h1 : (3 / 2 : ℝ) ^ (e r + 1) ≤ (3 / 2 : ℝ) ^ (4 * p + 2) :=
          pow_le_pow_right₀ (by norm_num) (by have := he_le r; omega)
        have h2 : Ψ ^ e r ≤ 1 := pow_le_one₀ hΨ_nn hΨ_hi
        have h3 : 4 * (3 / 2 : ℝ) ^ (e r + 1) * Ψ ^ e r ≤ 4 * (3 / 2 : ℝ) ^ (e r + 1) * 1 :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        linarith
      obtain ⟨hτ_int, hτ_norm⟩ := integral_prod_norm_le (μ := Measure.pi ν) h2p_pos
        (a := fun r x ↦ F r (τ r) x) (B := fun r ↦ b r + δ)
        (fun r ↦ by linarith [hb_nn r])
        (fun r ↦ hF_sm r (τ r))
        (fun r ↦ by simp_rw [hF_norm]; exact (hsf r (τ r)).2.2.1)
        (fun r ↦ by simp_rw [hF_norm]; exact (hsf r (τ r)).2.2.2)
      refine ⟨hτ_int, ?_⟩
      by_cases hsurv :
          ∀ k ∈ L, ∃ r : Fin (2 * p), idx r ≠ k ∧ ¬ ((ms r).get (τ r)).avoids k
      · have hsum_e : 2 * p + L.card ≤ ∑ r : Fin (2 * p), e r := by
          by_cases hbig : ∃ r0 : Fin (2 * p), 4 * p ≤ ((ms r0).get (τ r0)).num.length
          · obtain ⟨r0, hr0⟩ := hbig
            have h1 : 2 * p + L.card ≤ e r0 := by dsimp only [e]; omega
            exact h1.trans
              (Finset.single_le_sum (fun r _ ↦ Nat.zero_le (e r)) (Finset.mem_univ r0))
          · push Not at hbig
            have hstep_e : ∀ r : Fin (2 * p),
                ((S r).filter fun j ↦ ¬ ((ms r).get (τ r)).avoids j).card + 1 ≤ e r :=
              fun r ↦ by
                have hM := (monomialInv_def (4 * p) (idx r) (S r) _).mp
                  ((hms_spec r).2.1 _ (List.get_mem _ (τ r)))
                have hlt := hbig r
                rcases hM.2.2 with hcap | ⟨h0, hh0, _⟩ | hpos
                · omega
                · dsimp only [e]; omega
                · dsimp only [e]; omega
            have hLsub : L ⊆ Finset.univ.biUnion (fun r : Fin (2 * p) ↦
                (S r).filter fun j ↦ ¬ ((ms r).get (τ r)).avoids j) := by
              intro k hk
              obtain ⟨r, hne, hnav⟩ := hsurv k hk
              exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hk⟩, hnav⟩⟩
            have hLcard : L.card ≤ ∑ r : Fin (2 * p),
                ((S r).filter fun j ↦ ¬ ((ms r).get (τ r)).avoids j).card :=
              (Finset.card_le_card hLsub).trans Finset.card_biUnion_le
            have hsum_add : (∑ r : Fin (2 * p),
                ((S r).filter fun j ↦ ¬ ((ms r).get (τ r)).avoids j).card) + 2 * p =
                ∑ r : Fin (2 * p),
                  (((S r).filter fun j ↦ ¬ ((ms r).get (τ r)).avoids j).card + 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
            calc 2 * p + L.card
                ≤ (∑ r : Fin (2 * p),
                    ((S r).filter fun j ↦ ¬ ((ms r).get (τ r)).avoids j).card) + 2 * p := by
                  omega
              _ = ∑ r : Fin (2 * p),
                    (((S r).filter fun j ↦ ¬ ((ms r).get (τ r)).avoids j).card + 1) := hsum_add
              _ ≤ ∑ r : Fin (2 * p), e r := Finset.sum_le_sum fun r _ ↦ hstep_e r
        have hprodb : ∏ r : Fin (2 * p), b r ≤ B0 ^ (2 * p) * Ψ ^ (2 * p + L.card) := by
          have heq : ∏ r : Fin (2 * p), b r =
              (∏ r : Fin (2 * p), (4 * (3 / 2 : ℝ) ^ (e r + 1))) *
                Ψ ^ (∑ r : Fin (2 * p), e r) := by
            dsimp only [b]
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
          rw [heq]
          have h1 : ∏ r : Fin (2 * p), (4 * (3 / 2 : ℝ) ^ (e r + 1)) ≤ B0 ^ (2 * p) := by
            calc ∏ r : Fin (2 * p), (4 * (3 / 2 : ℝ) ^ (e r + 1))
                ≤ ∏ _r : Fin (2 * p), B0 := Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
                    fun r _ ↦ mul_le_mul_of_nonneg_left
                      (pow_le_pow_right₀ (by norm_num) (by have := he_le r; omega))
                      (by positivity)
              _ = B0 ^ (2 * p) := by simp [Finset.prod_const]
          have h2 : Ψ ^ (∑ r : Fin (2 * p), e r) ≤ Ψ ^ (2 * p + L.card) :=
            pow_le_pow_of_le_one hΨ_nn hΨ_hi hsum_e
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hpert := je_prod_add_le_prod_add_err b hb_nn hb_le hB0_nn hδ_nn
        calc ‖∫ x, (∏ r : Fin (2 * p), F r (τ r) x) ∂(Measure.pi ν)‖
            ≤ ∫ x, ‖∏ r : Fin (2 * p), F r (τ r) x‖ ∂(Measure.pi ν) :=
              norm_integral_le_integral_norm _
          _ ≤ ∏ r : Fin (2 * p), (b r + δ) := hτ_norm
          _ ≤ (∏ r : Fin (2 * p), b r) + (2 * p : ℝ) * (B0 + δ) ^ (2 * p - 1) * δ := by
              simpa [Nat.cast_mul, Nat.cast_ofNat] using hpert
          _ ≤ B0 ^ (2 * p) * Ψ ^ (2 * p + L.card) +
                (2 * p : ℝ) * (B0 + K_tail) ^ (2 * p) * (N : ℝ) ^ (fluctAvgTailExp p) *
                  q ^ ((4 * p : ℝ)⁻¹) := add_le_add hprodb htail_step
      · push Not at hsurv
        obtain ⟨k, hkL, hk_av⟩ := hsurv
        have hk_card : (Finset.univ.filter fun r : Fin (2 * p) ↦ idx r = k).card = 1 :=
          (Finset.mem_filter.mp hkL).2
        obtain ⟨r0, hr0_eq⟩ := Finset.card_eq_one.mp hk_card
        have hr0_idx : idx r0 = k := by
          have : r0 ∈ Finset.univ.filter fun r : Fin (2 * p) ↦ idx r = k := by simp [hr0_eq]
          exact (Finset.mem_filter.mp this).2
        have hr0_uniq : ∀ r : Fin (2 * p), r ≠ r0 → idx r ≠ k := fun r hne hEq ↦ by
          have : r ∈ Finset.univ.filter fun r' : Fin (2 * p) ↦ idx r' = k :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ r, hEq⟩
          rw [hr0_eq, Finset.mem_singleton] at this
          exact hne this
        let f0 : (UpperTri N → ℝ) → ℂ := fun u ↦ conjIf (sgnBool r0) (g_fac r0 (τ r0) u)
        let g0 : (UpperTri N → ℝ) → ℂ :=
          fun x ↦ ∏ r ∈ Finset.univ.erase r0, F r (τ r) x
        have hF0_eq : ∀ x, F r0 (τ r0) x = f0 x - condExpRow ν k f0 x := fun x ↦ by
          dsimp only [F, f0]
          rw [hr0_idx, fluctRow_conjIf, fluctRow_def]
        have hprod_eq : (fun x ↦ ∏ r : Fin (2 * p), F r (τ r) x) =
            fun x ↦ (f0 x - condExpRow ν k f0 x) * g0 x := by
          funext x
          rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ F r (τ r) x) (Finset.mem_univ r0),
            hF0_eq x]
        have hg0_indep : ∀ x y, g0 (replaceRow k x y) = g0 x := fun x y ↦ by
          dsimp only [g0]
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hav : ((ms r).get (τ r)).avoids k :=
            hk_av r (hr0_uniq r (Finset.ne_of_mem_erase hr))
          dsimp only [F]
          congr 1
          refine fluctRow_replaceRow_other ν (idx r) k (fun u w ↦ ?_) x y
          dsimp only [g_fac]
          rw [JResMonom.eval_replaceRow_of_avoids hav u w z]
        have hf0_sm : StronglyMeasurable f0 :=
          (continuous_conjIf _).comp_stronglyMeasurable
            (continuous_const.mul
              (((ms r0).get (τ r0)).continuous_eval hz_pos.ne')).stronglyMeasurable
        have hf0_int : Integrable (fun x ↦ ‖f0 x‖ ^ (2 * p)) (Measure.pi ν) := by
          simpa only [f0, norm_conjIf] using (hsf r0 (τ r0)).2.1
        have hcf0_int := (integral_norm_condExpRow_pow_le (ν := ν) k h2p_pos hf0_sm hf0_int).1
        have hmul_g0_int : ∀ (h0 : (UpperTri N → ℝ) → ℂ), StronglyMeasurable h0 →
            Integrable (fun x ↦ ‖h0 x‖ ^ (2 * p)) (Measure.pi ν) →
            Integrable (fun x ↦ h0 x * g0 x) (Measure.pi ν) := fun h0 hh0_sm hh0_int ↦ by
          let a' : Fin (2 * p) → (UpperTri N → ℝ) → ℂ :=
            fun r ↦ if r = r0 then h0 else F r (τ r)
          have ha'_int : ∀ r, Integrable (fun x ↦ ‖a' r x‖ ^ (2 * p)) (Measure.pi ν) :=
            fun r ↦ by
              dsimp only [a']; split_ifs with h
              · exact hh0_int
              · simp_rw [hF_norm]; exact (hsf r (τ r)).2.2.1
          have h1 := (integral_prod_norm_le (μ := Measure.pi ν) h2p_pos (a := a')
            (B := fun r ↦ (∫ x, ‖a' r x‖ ^ (2 * p) ∂(Measure.pi ν)) ^ ((2 * p : ℝ)⁻¹))
            (fun r ↦ Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
            (fun r ↦ by dsimp only [a']; split_ifs; exacts [hh0_sm, hF_sm r (τ r)])
            ha'_int
            (fun r ↦ by
              rw [← Real.rpow_natCast,
                ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
              push_cast
              rw [inv_mul_cancel₀ (by positivity), Real.rpow_one])).1
          have heq : (fun x ↦ ∏ r : Fin (2 * p), a' r x) = fun x ↦ h0 x * g0 x := by
            funext x
            rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ a' r x) (Finset.mem_univ r0)]
            dsimp only [a', g0]
            simp only [ite_true]
            congr 1
            exact Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
          exact heq ▸ h1
        have hfg_int := hmul_g0_int f0 hf0_sm hf0_int
        have hcg_int := hmul_g0_int (condExpRow ν k f0) (stronglyMeasurable_condExpRow k hf0_sm)
          hcf0_int
        have hzero : ∫ x, (∏ r : Fin (2 * p), F r (τ r) x) ∂(Measure.pi ν) = 0 := by
          rw [hprod_eq]
          exact integral_sub_condExpRow_mul_indep_eq_zero k hg0_indep hfg_int hcg_int
        rw [hzero, norm_zero]
        positivity
    have hsum_int : Integrable
        (fun x ↦ ∑ τ : (∀ r : Fin (2 * p), Fin (ms r).length),
          ∏ r : Fin (2 * p), F r (τ r) x)
        (Measure.pi ν) := integrable_finsetSum _ fun τ _ ↦ (hτ_bound τ).1
    refine ⟨hsum_int.congr hprod_ae.symm, ?_⟩
    have hcard_τ : (Fintype.card (∀ r : Fin (2 * p), Fin (ms r).length) : ℝ) ≤
        (8 * p + 2 : ℝ) ^ (4 * p ^ 2) := by
      rw [Fintype.card_pi]
      simp only [Fintype.card_fin]
      push_cast
      calc ∏ r : Fin (2 * p), ((ms r).length : ℝ)
          ≤ ∏ _r : Fin (2 * p), ((8 * p + 2 : ℝ) ^ (2 * p)) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun r _ ↦ ?_
            have h1 : (ms r).length ≤ (8 * p + 2) ^ (2 * p) :=
              (hms_spec r).1.trans (Nat.pow_le_pow_right (by omega) (hS_card r))
            exact_mod_cast h1
        _ = (8 * p + 2 : ℝ) ^ (4 * p ^ 2) := by
            rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
            congr 1; ring
    rw [integral_congr_ae hprod_ae,
      integral_finsetSum _ fun τ _ ↦ (hτ_bound τ).1]
    set Cτ : ℝ := B0 ^ (2 * p) * Ψ ^ (2 * p + L.card) +
      (2 * p : ℝ) * (B0 + K_tail) ^ (2 * p) * (N : ℝ) ^ (fluctAvgTailExp p) *
        q ^ ((4 * p : ℝ)⁻¹)
    calc ‖∑ τ : (∀ r : Fin (2 * p), Fin (ms r).length),
            ∫ x, (∏ r : Fin (2 * p), F r (τ r) x) ∂(Measure.pi ν)‖
        ≤ ∑ τ : (∀ r : Fin (2 * p), Fin (ms r).length),
            ‖∫ x, (∏ r : Fin (2 * p), F r (τ r) x) ∂(Measure.pi ν)‖ := norm_sum_le _ _
      _ ≤ ∑ _τ : (∀ r : Fin (2 * p), Fin (ms r).length), Cτ :=
          Finset.sum_le_sum fun τ _ ↦ (hτ_bound τ).2
      _ = (Fintype.card (∀ r : Fin (2 * p), Fin (ms r).length) : ℝ) * Cτ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * Cτ :=
          mul_le_mul_of_nonneg_right hcard_τ (by dsimp only [Cτ]; positivity)
      _ = (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) * Ψ ^ (2 * p + L.card) + tailOne := by
          dsimp only [Cτ, tailOne]; ring
  have hsum_norm : ∫ x, ‖∑ i : Fin N, Z i x‖ ^ (2 * p) ∂(Measure.pi ν) ≤
      ∑ idx : Fin (2 * p) → Fin N,
        ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
          Ψ ^ (2 * p + (singletonSet idx).card) + tailOne) := by
    have hnn : 0 ≤ ∫ x, ‖∑ i : Fin N, Z i x‖ ^ (2 * p) ∂(Measure.pi ν) :=
      integral_nonneg fun x ↦ by positivity
    have hof : ((∫ x, ‖∑ i : Fin N, Z i x‖ ^ (2 * p) ∂(Measure.pi ν) : ℝ) : ℂ) =
        ∫ x, ((‖∑ i : Fin N, Z i x‖ ^ (2 * p) : ℝ) : ℂ) ∂(Measure.pi ν) :=
      integral_ofReal.symm
    have hexp_pt : ∀ x, ((‖∑ i : Fin N, Z i x‖ ^ (2 * p) : ℝ) : ℂ) =
        ∑ idx : Fin (2 * p) → Fin N,
          ∏ r : Fin (2 * p), conjIf (sgnBool r) (Z (idx r) x) := fun x ↦ by
      rw [complex_norm_pow_two_mul_eq_prod_conjIf]
      simp_rw [conjIf_sum]
      exact Fintype.prod_sum fun r i ↦ conjIf (sgnBool r) (Z i x)
    calc ∫ x, ‖∑ i : Fin N, Z i x‖ ^ (2 * p) ∂(Measure.pi ν)
        = ‖((∫ x, ‖∑ i : Fin N, Z i x‖ ^ (2 * p) ∂(Measure.pi ν) : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ = ‖∫ x, (∑ idx : Fin (2 * p) → Fin N,
            ∏ r : Fin (2 * p), conjIf (sgnBool r) (Z (idx r) x)) ∂(Measure.pi ν)‖ := by
          rw [hof]; simp_rw [hexp_pt]
      _ = ‖∑ idx : Fin (2 * p) → Fin N,
            ∫ x, (∏ r : Fin (2 * p),
              conjIf (sgnBool r) (Z (idx r) x)) ∂(Measure.pi ν)‖ := by
          rw [integral_finsetSum _ fun idx _ ↦ (htuple idx).1]
      _ ≤ ∑ idx : Fin (2 * p) → Fin N,
            ‖∫ x, (∏ r : Fin (2 * p),
              conjIf (sgnBool r) (Z (idx r) x)) ∂(Measure.pi ν)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ idx : Fin (2 * p) → Fin N,
            ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
              Ψ ^ (2 * p + (singletonSet idx).card) + tailOne) :=
          Finset.sum_le_sum fun idx _ ↦ (htuple idx).2
  have hfactor : ∀ x, ‖m * ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i)‖ ^ (2 * p) =
      ((N : ℝ) ^ (2 * p))⁻¹ * ‖∑ i : Fin N, Z i x‖ ^ (2 * p) := fun x ↦ by
    have h1 : m * ((N : ℂ)⁻¹ * ∑ i : Fin N, jeRowFluct N x z i) =
        (N : ℂ)⁻¹ * ∑ i : Fin N, Z i x := by
      dsimp only [Z]
      rw [← mul_assoc, mul_comm m, mul_assoc, Finset.mul_sum]
    rw [h1, norm_mul, mul_pow, norm_inv, Complex.norm_natCast, inv_pow]
  have hmain_sum : ((N : ℝ) ^ (2 * p))⁻¹ *
      ∑ idx : Fin (2 * p) → Fin N,
        ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
          Ψ ^ (2 * p + (singletonSet idx).card)) ≤
      fluctAvgMainConst p * Ψ ^ (4 * p) := by
    have hmaps : ∀ idx ∈ (Finset.univ : Finset (Fin (2 * p) → Fin N)),
        (singletonSet idx).card ∈ Finset.range (2 * p + 1) := fun idx _ ↦ by
      rw [Finset.mem_range]
      have hle : (singletonSet idx).card ≤ 2 * p :=
        (Finset.card_le_card (singletonSet_subset_image idx)).trans
          (by simpa [Finset.card_fin] using Finset.card_image_le (f := idx) (s := Finset.univ))
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    set C0 : ℝ := (2 * p : ℝ) ^ (2 * p) * (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
      Ψ ^ (4 * p)
    have hterm : ∀ ℓ ∈ Finset.range (2 * p + 1),
        ((N : ℝ) ^ (2 * p))⁻¹ *
          ∑ idx ∈ Finset.univ.filter
              (fun i : Fin (2 * p) → Fin N ↦ (singletonSet i).card = ℓ),
            ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
              Ψ ^ (2 * p + (singletonSet idx).card)) ≤ C0 := fun ℓ hℓ_mem ↦ by
      have hℓ_le : ℓ ≤ 2 * p := by rw [Finset.mem_range] at hℓ_mem; omega
      let Fℓ := Finset.univ.filter fun i : Fin (2 * p) → Fin N ↦ (singletonSet i).card = ℓ
      have hcongr : ∑ idx ∈ Fℓ,
            ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
              Ψ ^ (2 * p + (singletonSet idx).card)) =
          (Fℓ.card : ℝ) *
            ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) * Ψ ^ (2 * p + ℓ)) := by
        rw [Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2],
          Finset.sum_const, nsmul_eq_mul]
      change ((N : ℝ) ^ (2 * p))⁻¹ * ∑ idx ∈ Fℓ, _ ≤ C0
      rw [hcongr]
      have hcard_ℓ : (Fℓ.card : ℝ) ≤
          (2 * p : ℝ) ^ (2 * p) * (N : ℝ) ^ ((2 * p + ℓ) / 2) := by
        exact_mod_cast card_singleton_tuples_le hN ℓ
      have hNΨ :
          ((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ ((2 * p + ℓ) / 2) * Ψ ^ (2 * p + ℓ) ≤
            Ψ ^ (4 * p) := by
        have h1 := inv_pow_mul_pow_half_le_inv_sqrt_pow hN hℓ_le
        have h2 : ((Real.sqrt (N : ℝ))⁻¹) ^ (2 * p - ℓ) ≤ Ψ ^ (2 * p - ℓ) :=
          pow_le_pow_left₀ (by positivity) hΨ_lo (2 * p - ℓ)
        calc ((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ ((2 * p + ℓ) / 2) * Ψ ^ (2 * p + ℓ)
            ≤ Ψ ^ (2 * p - ℓ) * Ψ ^ (2 * p + ℓ) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
          _ = Ψ ^ (4 * p) := by rw [← pow_add]; congr 1; omega
      calc ((N : ℝ) ^ (2 * p))⁻¹ *
              ((Fℓ.card : ℝ) *
                ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) * Ψ ^ (2 * p + ℓ)))
          ≤ ((N : ℝ) ^ (2 * p))⁻¹ *
              (((2 * p : ℝ) ^ (2 * p) * (N : ℝ) ^ ((2 * p + ℓ) / 2)) *
                ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) * Ψ ^ (2 * p + ℓ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_ℓ (by positivity)) (by positivity)
        _ = (2 * p : ℝ) ^ (2 * p) * (8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
              (((N : ℝ) ^ (2 * p))⁻¹ * (N : ℝ) ^ ((2 * p + ℓ) / 2) *
                Ψ ^ (2 * p + ℓ)) := by ring
        _ ≤ C0 := mul_le_mul_of_nonneg_left hNΨ (by positivity)
    calc ∑ ℓ ∈ Finset.range (2 * p + 1),
            ((N : ℝ) ^ (2 * p))⁻¹ *
              ∑ idx ∈ Finset.univ.filter
                  (fun i : Fin (2 * p) → Fin N ↦ (singletonSet i).card = ℓ),
                ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
                  Ψ ^ (2 * p + (singletonSet idx).card))
        ≤ ∑ _ℓ ∈ Finset.range (2 * p + 1), C0 := Finset.sum_le_sum hterm
      _ = (2 * p + 1 : ℝ) * C0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ = fluctAvgMainConst p * Ψ ^ (4 * p) := by
          rw [fluctAvgMainConst_def]; dsimp only [C0, B0]; ring
  have htail_sum : ((N : ℝ) ^ (2 * p))⁻¹ * ∑ _idx : Fin (2 * p) → Fin N, tailOne =
      fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p) * q ^ ((4 * p : ℝ)⁻¹) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
      fluctAvgTailConst_def]
    dsimp only [tailOne, B0, K_tail, fluctAvgFactorTailConst]
  simp_rw [hfactor]
  rw [integral_const_mul]
  calc ((N : ℝ) ^ (2 * p))⁻¹ * ∫ x, ‖∑ i : Fin N, Z i x‖ ^ (2 * p) ∂(Measure.pi ν)
      ≤ ((N : ℝ) ^ (2 * p))⁻¹ * ∑ idx : Fin (2 * p) → Fin N,
          ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
            Ψ ^ (2 * p + (singletonSet idx).card) + tailOne) :=
        mul_le_mul_of_nonneg_left hsum_norm (by positivity)
    _ = ((N : ℝ) ^ (2 * p))⁻¹ * ∑ idx : Fin (2 * p) → Fin N,
          ((8 * p + 2 : ℝ) ^ (4 * p ^ 2) * B0 ^ (2 * p) *
            Ψ ^ (2 * p + (singletonSet idx).card)) +
        ((N : ℝ) ^ (2 * p))⁻¹ * ∑ _idx : Fin (2 * p) → Fin N, tailOne := by
        rw [Finset.sum_add_distrib, mul_add]
    _ ≤ fluctAvgMainConst p * Ψ ^ (4 * p) +
          fluctAvgTailConst p μ * (N : ℝ) ^ (fluctAvgTailExp p) * q ^ ((4 * p : ℝ)⁻¹) := by
        rw [htail_sum]
        exact add_le_add_left hmain_sum _

end FluctuationAveraging

end ProbabilityTheory

end
