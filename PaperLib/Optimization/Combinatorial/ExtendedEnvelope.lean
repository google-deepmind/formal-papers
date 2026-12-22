module

public import PaperLib.Optimization.Combinatorial.PolymatroidExtreme
public import PaperLib.Optimization.Combinatorial.SubmodularSampling

/-!
# Extended-Polymatroid Envelopes and Boolean-Hypercube Epigraph Convex Hulls

Identifies the Lovász extension as the extended-polymatroid extreme-point support envelope over
all signed vectors, and proves the exact Boolean-hypercube epigraph convex-hull theorem:

* **Extended envelope and Lovász extension identity**: `extendedEnvelope f z`, defined as the
  supremum of `∑ e, π e * z e` over `π ∈ Set.extremePoints ℝ (extendedPolymatroid f)`, is attained
  at `lovaszExtension f z` (`isGreatest_extendedEnvelope`) and equals `lovaszExtension f z` for
  every (possibly signed) `z : E → ℝ` (`extendedEnvelope_eq_lovaszExtension`), yielding continuity
  of `lovaszExtension f` (`continuous_lovaszExtension`).
* **Boolean-hypercube epigraph convex hull and modular specialization**: `hypercubeEpigraph f`
  has convex hull equal to `{(z, y) | (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧ lovaszExtension f z ≤ y}`
  (`mem_convexHull_hypercubeEpigraph_iff`), and for modular set functions `S ↦ ∑ e ∈ S, w e`,
  `greedyVec` and `lovaszExtension` collapse to `w` and `z ↦ ∑ e, w e * z e`
  (`greedyVec_finsetSum`, `lovaszExtension_finsetSum`).
* **Non-vacuity and sharpness witnesses on `Fin 2`**: signed-vector agreement at `(1, -2)`, an
  interior convex-hull witness at `((1/2, 1/2), 1/2)`, and a strict-inclusion witness demonstrating
  that the global epigraph of `lovaszExtension f` differs from
  `convexHull ℝ (hypercubeEpigraph f)` outside `[0, 1]^E`.

## Main declarations

* `Optimization.Combinatorial.extendedEnvelope`,
  `Optimization.Combinatorial.extendedEnvelope_def`,
  `Optimization.Combinatorial.extendedEnvelope_zero`,
  `Optimization.Combinatorial.isGreatest_extendedEnvelope`,
  `Optimization.Combinatorial.extendedEnvelope_eq_lovaszExtension`,
  `Optimization.Combinatorial.lovaszExtension_eq_sup'_greedyVec`,
  `Optimization.Combinatorial.continuous_lovaszExtension`.
* `Optimization.Combinatorial.hypercubeEpigraph`,
  `Optimization.Combinatorial.hypercubeEpigraph_def`,
  `Optimization.Combinatorial.mem_hypercubeEpigraph_iff`,
  `Optimization.Combinatorial.indicator_mem_hypercubeEpigraph`,
  `Optimization.Combinatorial.mem_convexHull_hypercubeEpigraph_iff`,
  `Optimization.Combinatorial.greedyVec_finsetSum`,
  `Optimization.Combinatorial.lovaszExtension_finsetSum`.
* `Optimization.Combinatorial.exists_extendedEnvelope_eq_lovaszExtension_witness_fin_two`,
  `Optimization.Combinatorial.exists_mem_epigraph_lovaszExtension_notMem_convexHull_fin_two`.

## References

* Soumya Ranjan Pathy, Hamed Rahimian, *An Intersection Cutting Plane Algorithm for
  Chance-Constrained Programs with Finite Support*, arXiv:2609.33946 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace Optimization.Combinatorial

/-! ### Extended envelope and Lovász extension identity -/

section ExtendedEnvelope

variable {E : Type*} [Fintype E]

/-- The **extended envelope** of `f : Finset E → ℝ` evaluated at `z : E → ℝ`, defined as the
supremum of the linear objective `∑ e, π e * z e` over all extreme points `π` of
`extendedPolymatroid f`. -/
noncomputable def extendedEnvelope (f : Finset E → ℝ) (z : E → ℝ) : ℝ :=
  sSup ((fun π : E → ℝ ↦ ∑ e, π e * z e) '' Set.extremePoints ℝ (extendedPolymatroid f))

/-- Definitional formula for `extendedEnvelope`. -/
theorem extendedEnvelope_def (f : Finset E → ℝ) (z : E → ℝ) :
    extendedEnvelope f z =
      sSup ((fun π : E → ℝ ↦ ∑ e, π e * z e) '' Set.extremePoints ℝ (extendedPolymatroid f)) := by
  rw [extendedEnvelope]

/-- Evaluating `extendedEnvelope f` at `0` yields `0`. -/
@[simp, grind =]
theorem extendedEnvelope_zero (f : Finset E → ℝ) : extendedEnvelope f 0 = 0 := by
  rw [extendedEnvelope_def]
  by_cases hne : (Set.extremePoints ℝ (extendedPolymatroid f)).Nonempty
  · have himg : (fun π : E → ℝ ↦ ∑ e, π e * (0 : E → ℝ) e) ''
        Set.extremePoints ℝ (extendedPolymatroid f) = {0} := by
      ext y
      simp [hne]
    rw [himg, csSup_singleton]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]

/-- For normalized submodular `f`, `lovaszExtension f z` is the greatest value of `∑ e, π e * z e`
over all extreme points `π ∈ Set.extremePoints ℝ (extendedPolymatroid f)`. -/
theorem isGreatest_extendedEnvelope [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (z : E → ℝ) :
    IsGreatest ((fun π : E → ℝ ↦ ∑ e, π e * z e) ''
        Set.extremePoints ℝ (extendedPolymatroid f))
      (lovaszExtension f z) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hzσ⟩ := exists_equiv_antitone z
    refine ⟨greedyVec f σ, greedyVec_mem_extremePoints_extendedPolymatroid h0 hf σ, ?_⟩
    rw [lovaszExtension_eq_sum_greedyVec f hzσ]
    exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
  · rintro _ ⟨π, hπ, rfl⟩
    have hπ_base : π ∈ basePolyhedron f :=
      mem_basePolyhedron_of_mem_extremePoints_extendedPolymatroid h0 hf hπ
    calc
      ∑ e, π e * z e = ∑ e, z e * π e := Finset.sum_congr rfl fun e _ ↦ mul_comm _ _
      _ ≤ lovaszExtension f z := sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 z hπ_base

/-- **Extended Envelope Identity**: for any normalized submodular function `f : Finset E → ℝ` and
any (possibly signed) `z : E → ℝ`, `extendedEnvelope f z = lovaszExtension f z`. -/
theorem extendedEnvelope_eq_lovaszExtension [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (z : E → ℝ) :
    extendedEnvelope f z = lovaszExtension f z := by
  rw [extendedEnvelope_def]
  exact (isGreatest_extendedEnvelope h0 hf z).csSup_eq

/-- For normalized submodular `f`, `lovaszExtension f z` is the finite maximum of
`∑ e, z e * greedyVec f σ e` over all enumerations `σ : Fin (Fintype.card E) ≃ E`. -/
theorem lovaszExtension_eq_sup'_greedyVec [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) (z : E → ℝ) :
    lovaszExtension f z =
      (Finset.univ : Finset (Fin (Fintype.card E) ≃ E)).sup'
        ⟨(Fintype.equivFin E).symm, Finset.mem_univ _⟩
        (fun σ ↦ ∑ e, z e * greedyVec f σ e) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, hzσ⟩ := exists_equiv_antitone z
    rw [lovaszExtension_eq_sum_greedyVec f hzσ]
    exact Finset.le_sup' (fun τ ↦ ∑ e, z e * greedyVec f τ e) (Finset.mem_univ σ)
  · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    exact sum_mul_le_lovaszExtension_of_mem_basePolyhedron h0 z
      (greedyVec_mem_basePolyhedron h0 hf σ)

/-- For normalized submodular `f : Finset E → ℝ`, `lovaszExtension f` is continuous on `E → ℝ`. -/
theorem continuous_lovaszExtension [DecidableEq E] {f : Finset E → ℝ} (h0 : f ∅ = 0)
    (hf : TauCeti.IsSubmodular f) : Continuous (lovaszExtension f) := by
  have heq : lovaszExtension f = fun z ↦
      (Finset.univ : Finset (Fin (Fintype.card E) ≃ E)).sup'
        ⟨(Fintype.equivFin E).symm, Finset.mem_univ _⟩
        (fun σ ↦ ∑ e, z e * greedyVec f σ e) :=
    funext (lovaszExtension_eq_sup'_greedyVec h0 hf)
  rw [heq]
  refine Continuous.finset_sup'_apply _ fun σ _ ↦ ?_
  fun_prop

end ExtendedEnvelope

/-! ### Boolean-hypercube epigraph convex hull and modular specialization -/

section HypercubeEpigraph

variable {E : Type*}

/-- The **Boolean-hypercube epigraph** of `f : Finset E → ℝ`, consisting of pairs `(x, y)` with
`x ∈ {0, 1}^E` and `f {e | x e = 1} ≤ y`. -/
noncomputable def hypercubeEpigraph [Fintype E] (f : Finset E → ℝ) : Set ((E → ℝ) × ℝ) := by
  classical
  exact {p | (∀ e, p.1 e = 0 ∨ p.1 e = 1) ∧ f (Finset.univ.filter fun e ↦ p.1 e = 1) ≤ p.2}

/-- Definitional formula for `hypercubeEpigraph`. -/
theorem hypercubeEpigraph_def [Fintype E] (f : Finset E → ℝ) :
    hypercubeEpigraph f = by
      classical
      exact {p | (∀ e, p.1 e = 0 ∨ p.1 e = 1) ∧
        f (Finset.univ.filter fun e ↦ p.1 e = 1) ≤ p.2} := by
  rw [hypercubeEpigraph]

/-- Membership characterization for `hypercubeEpigraph f`. -/
@[simp, grind =]
theorem mem_hypercubeEpigraph_iff [Fintype E] {f : Finset E → ℝ} {p : (E → ℝ) × ℝ} :
    p ∈ hypercubeEpigraph f ↔
      (∀ e, p.1 e = 0 ∨ p.1 e = 1) ∧
        f (@Finset.filter E (fun e ↦ p.1 e = 1) (Classical.decPred _) Finset.univ) ≤ p.2 := by
  rw [hypercubeEpigraph_def]
  rfl

/-- Every indicator-value pair `(1_S, y)` with `f S ≤ y` belongs to `hypercubeEpigraph f`. -/
theorem indicator_mem_hypercubeEpigraph [Fintype E] [DecidableEq E] (f : Finset E → ℝ)
    (S : Finset E) {y : ℝ} (hy : f S ≤ y) :
    ((fun e ↦ if e ∈ S then (1 : ℝ) else 0), y) ∈ hypercubeEpigraph f := by
  rw [mem_hypercubeEpigraph_iff]
  refine ⟨fun e ↦ by by_cases he : e ∈ S <;> simp [he], ?_⟩
  have hfilt : @Finset.filter E (fun e ↦ (if e ∈ S then (1 : ℝ) else 0) = 1)
      (Classical.decPred _) Finset.univ = S := by
    ext e
    by_cases he : e ∈ S <;> simp [he]
  simpa only [hfilt] using hy

private lemma sum_sub_add_last_eq_first {m : ℕ} (t : Fin (m + 2) → ℝ) :
    (∑ k : Fin (m + 1), (t k.castSucc - t k.succ)) + t (Fin.last (m + 1)) = t 0 := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun i : Fin (d + 2) ↦ t i.castSucc)
    have hmid : ∑ i : Fin (d + 1), (t i.castSucc.castSucc - t i.succ.castSucc) =
        ∑ i : Fin (d + 1), (t i.castSucc.castSucc - t i.castSucc.succ) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [show i.succ.castSucc = i.castSucc.succ from Fin.ext rfl]
    calc
      (∑ i : Fin (d + 1), (t i.castSucc.castSucc - t i.succ.castSucc) +
          (t (Fin.last (d + 1)).castSucc - t (Fin.last (d + 1)).succ)) +
          t (Fin.last (d + 2)) =
        ((∑ i : Fin (d + 1), (t i.castSucc.castSucc - t i.castSucc.succ)) +
          t (Fin.last (d + 1)).castSucc) +
          (t (Fin.last (d + 2)) - t (Fin.last (d + 1)).succ) := by
        rw [hmid]; ring
      _ = t 0 + 0 := by
        rw [show (Fin.last (d + 1)).succ = Fin.last (d + 2) from rfl, sub_self]
        exact congrArg (· + 0) (by simpa [Fin.castSucc_zero] using hprev)
      _ = t 0 := add_zero _

private lemma sum_sub_ite_lt {d : ℕ} (t : Fin (d + 3) → ℝ) (i : Fin (d + 1)) :
    ∑ k : Fin (d + 2), (t k.castSucc - t k.succ) * (if i.val < k.val then (1 : ℝ) else 0) =
      t ⟨i.val + 1, by omega⟩ - t (Fin.last (d + 2)) := by
  induction d with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    simp [Fin.sum_univ_two]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceIte, mul_zero, zero_add]
    cases i using Fin.cases with
    | zero =>
      have hsucc : ∀ k : Fin (m + 2),
          (if (0 : Fin (m + 2)).val < k.succ.val then (1 : ℝ) else 0) = 1 := fun k ↦ by simp
      simp only [hsucc, mul_one]
      have htel := sum_sub_add_last_eq_first (fun j : Fin (m + 3) ↦ t j.succ)
      have hmid : ∑ k : Fin (m + 2), (t k.succ.castSucc - t k.succ.succ) =
          ∑ k : Fin (m + 2), (t k.castSucc.succ - t k.succ.succ) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl]
      calc
        ∑ k : Fin (m + 2), (t k.succ.castSucc - t k.succ.succ) =
            ∑ k : Fin (m + 2), (t k.castSucc.succ - t k.succ.succ) := hmid
        _ = t (Fin.succ 0) - t (Fin.last (m + 2)).succ := by linear_combination htel
        _ = t ⟨(0 : Fin (m + 2)).val + 1, by omega⟩ - t (Fin.last (m + 3)) := rfl
    | succ j =>
      have hih := ih (fun r : Fin (m + 3) ↦ t r.succ) j
      have hmid : ∑ k : Fin (m + 2),
          (t k.succ.castSucc - t k.succ.succ) * (if j.succ.val < k.succ.val then (1 : ℝ) else 0) =
          ∑ k : Fin (m + 2),
            (t k.castSucc.succ - t k.succ.succ) * (if j.val < k.val then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [show k.succ.castSucc = k.castSucc.succ from Fin.ext rfl]
          simp [Fin.val_succ]
      rw [hmid, hih]
      rfl

/-- **Convex Hull of the Boolean-Hypercube Epigraph**: for normalized submodular `f : Finset E → ℝ`,
`convexHull ℝ (hypercubeEpigraph f)` is the box-restricted epigraph
`{(z, y) | (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧ lovaszExtension f z ≤ y}`. -/
theorem mem_convexHull_hypercubeEpigraph_iff [Fintype E] [DecidableEq E] {f : Finset E → ℝ}
    (h0 : f ∅ = 0) (hf : TauCeti.IsSubmodular f) {z : E → ℝ} {y : ℝ} :
    (z, y) ∈ convexHull ℝ (hypercubeEpigraph f) ↔
      (∀ e, 0 ≤ z e ∧ z e ≤ 1) ∧ lovaszExtension f z ≤ y := by
  classical
  constructor
  · intro hmem
    let B : Set ((E → ℝ) × ℝ) :=
      {p | (∀ e, 0 ≤ p.1 e ∧ p.1 e ≤ 1) ∧ lovaszExtension f p.1 ≤ p.2}
    have hsub : hypercubeEpigraph f ⊆ B := by
      rintro ⟨x, r⟩ hp
      rw [mem_hypercubeEpigraph_iff] at hp
      refine ⟨fun e ↦ ?_, ?_⟩
      · rcases hp.1 e with hzero | hone
        · rw [hzero]; exact ⟨le_rfl, zero_le_one⟩
        · rw [hone]; exact ⟨zero_le_one, le_rfl⟩
      · set S : Finset E := Finset.univ.filter fun e ↦ x e = 1
        have hx_ind : x = fun e ↦ if e ∈ S then 1 else 0 := by
          ext e
          rcases hp.1 e with hzero | hone
          · have hx0 : x e = 0 := hzero
            have heS : e ∉ S := by simp [S, hx0]
            simp [heS, hx0]
          · have hx1 : x e = 1 := hone
            have heS : e ∈ S := by simp [S, hx1]
            simp [heS, hx1]
        have heq_filt :
            S = @Finset.filter E (fun e ↦ x e = 1) (Classical.decPred _) Finset.univ := by
          ext e; simp [S]
        calc
          lovaszExtension f x = lovaszExtension f (fun e ↦ if e ∈ S then 1 else 0) := by
            rw [← hx_ind]
          _ = f S := lovaszExtension_indicator_of_map_empty h0 S
          _ ≤ r := by simpa only [heq_filt] using hp.2
    have hconv : Convex ℝ B := by
      rw [convex_iff_add_mem]
      rintro ⟨x₁, r₁⟩ ⟨hx₁, hr₁⟩ ⟨x₂, r₂⟩ ⟨hx₂, hr₂⟩ a b ha hb hab
      refine ⟨fun e ↦ ⟨add_nonneg (mul_nonneg ha (hx₁ e).1) (mul_nonneg hb (hx₂ e).1), ?_⟩, ?_⟩
      · calc
          a * x₁ e + b * x₂ e ≤ a * 1 + b * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (hx₁ e).2 ha)
              (mul_le_mul_of_nonneg_left (hx₂ e).2 hb)
          _ = 1 := by rw [← add_mul, hab, one_mul]
      · have hconv_f := (hf.convexOn_lovaszExtension h0).2 (Set.mem_univ x₁) (Set.mem_univ x₂)
          ha hb hab
        calc
          lovaszExtension f (a • x₁ + b • x₂) ≤
              a • lovaszExtension f x₁ + b • lovaszExtension f x₂ := hconv_f
          _ ≤ a * r₁ + b * r₂ := by
            simp only [smul_eq_mul]
            exact add_le_add (mul_le_mul_of_nonneg_left hr₁ ha)
              (mul_le_mul_of_nonneg_left hr₂ hb)
    exact convexHull_min hsub hconv hmem
  · rintro ⟨hz_box, hy_le⟩
    cases hcard : Fintype.card E with
    | zero =>
      have : IsEmpty E := Fintype.card_eq_zero_iff.mp hcard
      have hlov : lovaszExtension f z = 0 := by rw [lovaszExtension_def]; simp
      rw [hlov] at hy_le
      refine subset_convexHull ℝ (hypercubeEpigraph f) ?_
      rw [mem_hypercubeEpigraph_iff]
      refine ⟨fun e ↦ isEmptyElim e, ?_⟩
      have hfilt : @Finset.filter E (fun e ↦ z e = 1) (Classical.decPred _) Finset.univ = ∅ :=
        Finset.eq_empty_of_isEmpty _
      simpa only [hfilt, h0] using hy_le
    | succ d =>
      let eCast : Fin (d + 1) ≃ Fin (Fintype.card E) := finCongr hcard.symm
      obtain ⟨σ₀, hzσ₀⟩ := exists_equiv_antitone z
      let σ : Fin (d + 1) ≃ E := eCast.trans σ₀
      have hzσ : Antitone (z ∘ σ) := fun i j hij ↦ hzσ₀ (show eCast i ≤ eCast j from hij)
      let t : Fin (d + 3) → ℝ := fun k ↦
        if hk0 : k.val = 0 then 1
        else if hk : k.val ≤ d + 1 then
          z (σ ⟨k.val - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos) hk⟩)
        else 0
      have ht0 : t 0 = 1 := by simp [t]
      have ht_last : t (Fin.last (d + 2)) = 0 := by simp [t]
      have ht_mid : ∀ i : Fin (d + 1), t ⟨i.val + 1, by omega⟩ = z (σ i) := fun i ↦ by
        simp [t, show i.val + 1 ≤ d + 1 from i.isLt]
      let w : Fin (d + 2) → ℝ := fun k ↦ t k.castSucc - t k.succ
      have hw_nonneg : ∀ k : Fin (d + 2), 0 ≤ w k := fun k ↦ by
        refine sub_nonneg.mpr ?_
        by_cases hk0 : k.val = 0
        · have h0' : k.castSucc = 0 := Fin.ext hk0
          have h1' : k.succ = ⟨(0 : Fin (d + 1)).val + 1, by omega⟩ := Fin.ext (by simp [hk0])
          rw [h0', h1', ht0, ht_mid 0]
          exact (hz_box (σ 0)).2
        · by_cases hk_last : k.val = d + 1
          · have h1' : k.castSucc = ⟨(Fin.last d).val + 1, by omega⟩ := Fin.ext (by simp [hk_last])
            have h2' : k.succ = Fin.last (d + 2) := Fin.ext (by simp [hk_last])
            rw [h1', h2', ht_mid (Fin.last d), ht_last]
            exact (hz_box (σ (Fin.last d))).1
          · have hlt : k.val < d + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hk_last
            let j : Fin d := ⟨k.val - 1, by omega⟩
            have h1' : k.castSucc = ⟨j.castSucc.val + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
            have h2' : k.succ = ⟨j.succ.val + 1, by omega⟩ := Fin.ext (by simp [j]; omega)
            rw [h1', h2', ht_mid j.castSucc, ht_mid j.succ]
            exact hzσ (Fin.castSucc_le_succ j)
      have hw_sum : ∑ k : Fin (d + 2), w k = 1 := by
        simpa [w, ht_last, ht0] using sum_sub_add_last_eq_first t
      let delta : ℝ := y - lovaszExtension f z
      have hdelta : 0 ≤ delta := sub_nonneg.mpr hy_le
      let ind : Finset E → E → ℝ := fun S e ↦ if e ∈ S then 1 else 0
      let p : Fin (d + 2) → (E → ℝ) × ℝ := fun k ↦
        (ind (chainPrefix σ k), f (chainPrefix σ k) + delta)
      have hp_mem : ∀ k : Fin (d + 2), p k ∈ hypercubeEpigraph f := fun k ↦
        indicator_mem_hypercubeEpigraph f (chainPrefix σ k) (le_add_of_nonneg_right hdelta)
      have hfst : ∑ k : Fin (d + 2), w k • ind (chainPrefix σ k) = z := by
        ext e
        set i : Fin (d + 1) := σ.symm e
        have he : e = σ i := (σ.apply_symm_apply e).symm
        rw [he, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, ind, mem_chainPrefix_iff, Equiv.symm_apply_apply]
        simpa [w, ht_mid i, ht_last] using sum_sub_ite_lt t i
      have hsnd_f : ∑ k : Fin (d + 2), w k * f (chainPrefix σ k) = lovaszExtension f z := by
        have htel := lovaszExtension_add_empty_eq_sum_chainPrefix f hzσ
        rw [h0, add_zero] at htel
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hw0 : w 0 = 1 - z (σ 0) := by
          dsimp only [w]
          rw [show (0 : Fin (d + 2)).castSucc = 0 from rfl,
            show (0 : Fin (d + 2)).succ = ⟨(0 : Fin (d + 1)).val + 1, by omega⟩ from rfl,
            ht0, ht_mid 0]
        have h0_term : w 0 * f (chainPrefix σ 0) = (1 - z (σ 0)) * f ∅ := by
          rw [hw0, chainPrefix_zero]
        have hmid_terms : ∑ j : Fin d, w j.castSucc.succ * f (chainPrefix σ j.castSucc.succ) =
            ∑ j : Fin d, (z (σ j.castSucc) - z (σ j.succ)) * f (chainPrefix σ j.castSucc.succ) :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hwj : w j.castSucc.succ = z (σ j.castSucc) - z (σ j.succ) := by
              dsimp only [w]
              rw [show j.castSucc.succ.castSucc = ⟨j.castSucc.val + 1, by omega⟩ from
                  Fin.ext (by simp),
                show j.castSucc.succ.succ = ⟨j.succ.val + 1, by omega⟩ from Fin.ext (by simp),
                ht_mid j.castSucc, ht_mid j.succ]
            rw [hwj]
        have hlast_term : w (Fin.last d).succ * f (chainPrefix σ (Fin.last d).succ) =
            z (σ (Fin.last d)) * f Finset.univ := by
          have hwlast : w (Fin.last d).succ = z (σ (Fin.last d)) := by
            dsimp only [w]
            rw [show (Fin.last d).succ.castSucc = ⟨(Fin.last d).val + 1, by omega⟩ from
                Fin.ext (by simp),
              show (Fin.last d).succ.succ = Fin.last (d + 2) from Fin.ext (by simp),
              ht_mid (Fin.last d), ht_last, sub_zero]
          have hlast_eq : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := rfl
          rw [hwlast, hlast_eq, chainPrefix_last]
        rw [h0_term, hmid_terms, hlast_term, h0, mul_zero, htel]
        ring
      have hsnd : ∑ k : Fin (d + 2), w k * (f (chainPrefix σ k) + delta) = y := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul, hsnd_f,
          delta]
        ring
      have hcomb : ∑ k : Fin (d + 2), w k • p k = (z, y) := by
        ext e
        · simpa [p, Prod.fst_sum] using congrFun hfst e
        · simpa [p, Prod.snd_sum] using hsnd
      rw [← hcomb]
      exact (convex_convexHull ℝ (hypercubeEpigraph f)).sum_mem
        (fun k _ ↦ hw_nonneg k) hw_sum (fun k _ ↦ subset_convexHull ℝ _ (hp_mem k))

/-- For a modular set function `S ↦ ∑ e ∈ S, w e`, every greedy vector equals `w`. -/
theorem greedyVec_finsetSum [DecidableEq E] {K : Type*} [AddCommGroup K] {n : ℕ}
    (w : E → K) (σ : Fin n ≃ E) :
    greedyVec (fun S : Finset E ↦ ∑ e ∈ S, w e) σ = w := by
  ext e
  rw [greedyVec_apply]
  refine marginalReturn_finsetSum_of_notMem w ?_
  simp

/-- For a modular set function `S ↦ ∑ e ∈ S, w e`, the Lovász extension evaluates to the linear
functional `z ↦ ∑ e, w e * z e`. -/
theorem lovaszExtension_finsetSum [Fintype E] {K : Type*} [CommRing K] [LinearOrder K]
    (w z : E → K) :
    lovaszExtension (fun S : Finset E ↦ ∑ e ∈ S, w e) z = ∑ e : E, w e * z e := by
  classical
  obtain ⟨σ, hzσ⟩ := exists_equiv_antitone z
  rw [lovaszExtension_eq_sum_greedyVec _ hzσ, greedyVec_finsetSum]
  exact Finset.sum_congr rfl fun e _ ↦ mul_comm _ _

end HypercubeEpigraph

/-! ### Non-vacuity and sharpness witnesses on `Fin 2` -/

section Witnesses

private lemma greedyVec_uniformCapOne_refl_aux :
    greedyVec (fun S : Finset (Fin 2) ↦ (uniformCapOneFinTwo S : ℝ)) (Equiv.refl (Fin 2)) =
      ![1, 0] := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (uniformCapOneFinTwo S : ℝ)
  ext i
  fin_cases i
  · have hg := greedyVec_sigma f (Equiv.refl (Fin 2)) 0
    have hp1 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).succ = {0} := by decide
    have hp0 : chainPrefix (Equiv.refl (Fin 2)) (0 : Fin 2).castSucc = ∅ := by decide
    simp only [Equiv.refl_apply, hp1, hp0] at hg
    simpa [f, uniformCapOneFinTwo_apply] using hg
  · have hg := greedyVec_sigma f (Equiv.refl (Fin 2)) 1
    have hp2 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).succ = {0, 1} := by decide
    have hp1 : chainPrefix (Equiv.refl (Fin 2)) (1 : Fin 2).castSucc = {0} := by decide
    simp only [Equiv.refl_apply, hp2, hp1] at hg
    simpa [f, uniformCapOneFinTwo_apply] using hg

/-- Concrete witness on `Fin 2`: for the normalized submodular rank-`1` cap function,
`extendedEnvelope f` and `lovaszExtension f` agree at the signed vector `(1, -2)` with value `1`,
and `((1/2, 1/2), 1/2)` lies in `convexHull ℝ (hypercubeEpigraph f)`. -/
theorem exists_extendedEnvelope_eq_lovaszExtension_witness_fin_two :
    ∃ f : Finset (Fin 2) → ℝ, f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      extendedEnvelope f ![1, -2] = 1 ∧ lovaszExtension f ![1, -2] = 1 ∧
      (![(1 / 2 : ℝ), 1 / 2], (1 / 2 : ℝ)) ∈ convexHull ℝ (hypercubeEpigraph f) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (uniformCapOneFinTwo S : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  have hf : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    dsimp only [f]
    exact_mod_cast isPolymatroidFn_uniformCapOneFinTwo.submodular.apply S T
  have hanti_signed : Antitone ((![(1 : ℝ), -2] : Fin 2 → ℝ) ∘ Equiv.refl (Fin 2)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
    norm_num
  have hlov_signed : lovaszExtension f ![1, -2] = 1 := by
    rw [lovaszExtension_eq_sum_greedyVec f hanti_signed, greedyVec_uniformCapOne_refl_aux,
      Fin.sum_univ_two]
    norm_num
  have henv_signed : extendedEnvelope f ![1, -2] = 1 :=
    (extendedEnvelope_eq_lovaszExtension h0 hf ![1, -2]).trans hlov_signed
  have hanti_half : Antitone ((![(1 / 2 : ℝ), 1 / 2] : Fin 2 → ℝ) ∘ Equiv.refl (Fin 2)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hlov_half : lovaszExtension f ![1 / 2, 1 / 2] = 1 / 2 := by
    rw [lovaszExtension_eq_sum_greedyVec f hanti_half, greedyVec_uniformCapOne_refl_aux,
      Fin.sum_univ_two]
    norm_num
  have hch : (![(1 / 2 : ℝ), 1 / 2], (1 / 2 : ℝ)) ∈ convexHull ℝ (hypercubeEpigraph f) := by
    rw [mem_convexHull_hypercubeEpigraph_iff h0 hf, hlov_half]
    refine ⟨fun e ↦ ?_, le_rfl⟩
    fin_cases e <;> norm_num
  exact ⟨f, h0, hf, henv_signed, hlov_signed, hch⟩

/-- Domain-restriction sharpness witness on `Fin 2`: the global epigraph of `lovaszExtension f`
strictly contains `convexHull ℝ (hypercubeEpigraph f)`, as witnessed by
`((2, 0), lovaszExtension f (2, 0))` lying outside `[0, 1]^2 × ℝ`. -/
theorem exists_mem_epigraph_lovaszExtension_notMem_convexHull_fin_two :
    ∃ (f : Finset (Fin 2) → ℝ) (p : (Fin 2 → ℝ) × ℝ),
      f ∅ = 0 ∧ TauCeti.IsSubmodular f ∧
      lovaszExtension f p.1 ≤ p.2 ∧
      p ∉ convexHull ℝ (hypercubeEpigraph f) ∧
      {q : (Fin 2 → ℝ) × ℝ | lovaszExtension f q.1 ≤ q.2} ≠ convexHull ℝ (hypercubeEpigraph f) := by
  let f : Finset (Fin 2) → ℝ := fun S ↦ (uniformCapOneFinTwo S : ℝ)
  have h0 : f ∅ = 0 := by simp [f]
  have hf : TauCeti.IsSubmodular f := by
    rw [TauCeti.isSubmodular_def]
    intro S T
    dsimp only [f]
    exact_mod_cast isPolymatroidFn_uniformCapOneFinTwo.submodular.apply S T
  let p : (Fin 2 → ℝ) × ℝ := (![(2 : ℝ), 0], lovaszExtension f ![2, 0])
  have hp_not : p ∉ convexHull ℝ (hypercubeEpigraph f) := by
    intro hmem
    have hbox := ((mem_convexHull_hypercubeEpigraph_iff h0 hf).mp hmem).1 0
    norm_num [p] at hbox
  have hne : {q : (Fin 2 → ℝ) × ℝ | lovaszExtension f q.1 ≤ q.2} ≠
      convexHull ℝ (hypercubeEpigraph f) := by
    intro heq
    apply hp_not
    rw [← heq]
    exact show lovaszExtension f p.1 ≤ p.2 from le_rfl
  exact ⟨f, p, h0, hf, le_rfl, hp_not, hne⟩

end Witnesses

end Optimization.Combinatorial
