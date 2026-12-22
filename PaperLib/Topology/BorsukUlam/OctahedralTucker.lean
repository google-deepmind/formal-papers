module

public import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Classical Euclidean Borsuk–Ulam Coincidence and the Octahedral Tucker Lemma

This module derives the classical Euclidean Borsuk–Ulam coincidence and odd-map zero theorems from
the general-dimension antipodal non-existence theorem (`no_antipodal_map_sphere_succ`), develops
the canonical face partial order and support API for sign vectors `ι → SignType`, and proves the
Octahedral Tucker Lemma under standard Lean axioms via elementary continuous tent-threshold
weights.

## Main declarations

* `exists_zero_of_continuous_odd_sphere`, `exists_antipodal_eq_of_continuous_sphere`,
  `exists_zero_of_continuous_odd_sphere_euclidean`,
  `exists_antipodal_eq_of_continuous_sphere_euclidean`,
  `exists_zero_of_continuous_odd_sphere_finrank`, and
  `exists_antipodal_eq_of_continuous_sphere_finrank`: classical Borsuk–Ulam zero and antipodal
  coincidence theorems on unit Euclidean spheres $S^r \subset \mathbb{R}^{r+1}$ into $\mathbb{R}^m$
  and finite-dimensional real normed spaces of dimension $\le r$.
* `SignVec.FaceLE`, `SignVec.signSupport`, `SignVec.intSignVecEquiv`, and
  `SignVec.nonzeroIntSignVecEquiv`: the face partial order on sign vectors `ι → SignType`, finite
  support finsets, and explicit equivalences with $\{-1, 0, 1\}$-valued integer vectors.
* `octahedralMinPos`, `octahedralMaxZero`, `octahedralWeight`, `exists_octahedralWeight_pos`, and
  `faceLE_or_faceLE_of_octahedralWeight_pos`: continuous antipodally symmetric tent-threshold
  weights whose simultaneously active sign vectors are pairwise comparable in `SignVec.FaceLE`.
* `octahedral_tucker_succ`, `octahedral_tucker`, `octahedral_tucker_fin`,
  `octahedral_tucker_fin_abs`, and `octahedral_tucker_int_fin`: the Octahedral Tucker Lemma over
  arbitrary finite index types and `Fin N`, together with concrete `N = 2` non-vacuity and
  all-dimension label-bound sharpness witnesses (`SignVec.firstNonzeroLabel`).

## References

* W. T. Gowers, K. Wyczesany, *High-dimensional tennis balls*, arXiv:1912.10679 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section ClassicalBorsukUlam

private def antipodalToMetricSphere {n : ℕ} (x : AntipodalSphere n) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨x.val, mem_sphere_zero_iff_norm.mpr (AntipodalSphere.norm_val x)⟩

private lemma continuous_antipodalToMetricSphere {n : ℕ} :
    Continuous (antipodalToMetricSphere (n := n)) :=
  AntipodalSphere.continuous_val.subtype_mk _

private lemma antipodalToMetricSphere_smul_of_ne_one {n : ℕ} {g : Multiplicative (ZMod 2)}
    (hg : g ≠ 1) (x : AntipodalSphere n) :
    antipodalToMetricSphere (g • x) = -antipodalToMetricSphere x := by
  apply Subtype.ext; change (g • x).val = -x.val
  rw [AntipodalSphere.val_smul, SignCharacter.zmod2Sign_of_ne_one hg, neg_one_smul]

private def padToEuclidean {r m : ℕ} (v : Fin m → ℝ) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun j : Fin r ↦ if hj : j.val < m then v ⟨j.val, hj⟩ else 0

private lemma padToEuclidean_neg {r m : ℕ} (v : Fin m → ℝ) :
    padToEuclidean (r := r) (-v) = -padToEuclidean (r := r) v := by
  ext j; simp only [padToEuclidean, PiLp.toLp_apply, PiLp.neg_apply, Pi.neg_apply]
  split_ifs <;> simp

private lemma padToEuclidean_ne_zero {r m : ℕ} (hm : m ≤ r) {v : Fin m → ℝ} (hv : v ≠ 0) :
    padToEuclidean (r := r) v ≠ 0 := fun h0 ↦ hv <| funext fun i ↦ by
  simpa [padToEuclidean, i.isLt] using
    congrArg (fun w : EuclideanSpace ℝ (Fin r) ↦ w ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) h0

private lemma continuous_padToEuclidean {r m : ℕ} :
    Continuous (padToEuclidean (r := r) (m := m)) := by
  rw [← (EuclideanSpace.equiv (Fin r) ℝ).comp_continuous_iff, continuous_pi_iff]; intro j
  by_cases hj : j.val < m
  · simpa [padToEuclidean, hj] using continuous_apply (⟨j.val, hj⟩ : Fin m)
  · simpa [padToEuclidean, hj] using (continuous_const : Continuous fun _ : Fin m → ℝ ↦ (0 : ℝ))

/-- **Borsuk–Ulam odd-map zero theorem on Euclidean spheres**: for all `r, m : ℕ` with `m ≤ r`,
every continuous odd map `ψ : S^r → (Fin m → ℝ)` vanishes at some point of the unit sphere. -/
theorem exists_zero_of_continuous_odd_sphere {r m : ℕ} (hm : m ≤ r)
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → (Fin m → ℝ)}
    (hψ_cont : Continuous ψ) (hψ_odd : ∀ x, ψ (-x) = -ψ x) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, ψ x = 0 := by
  by_contra! hne
  let u : AntipodalSphere (r + 1) → EuclideanSpace ℝ (Fin r) :=
    fun x ↦ padToEuclidean (ψ (antipodalToMetricSphere x))
  have hu_ne : ∀ x, u x ≠ 0 := fun x ↦ padToEuclidean_ne_zero hm (hne (antipodalToMetricSphere x))
  have hu_cont : Continuous u :=
    continuous_padToEuclidean.comp (hψ_cont.comp continuous_antipodalToMetricSphere)
  let f : AntipodalSphere (r + 1) → AntipodalSphere r := fun x ↦
    ⟨‖u x‖⁻¹ • u x, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne x))]⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      (((continuous_norm.comp hu_cont).inv₀ fun x ↦ norm_ne_zero_iff.mpr (hu_ne x)).smul hu_cont) _
  have hf_anti : ∀ g : Multiplicative (ZMod 2), ∀ x : AntipodalSphere (r + 1),
      f (g • x) = g • f x := by
    intro g x
    by_cases hg : g = 1
    · subst hg; rw [one_smul, one_smul]
    · apply AntipodalSphere.ext; intro j
      rw [AntipodalSphere.val_smul_apply, SignCharacter.zmod2Sign_of_ne_one hg, neg_one_mul]
      have hu_smul : u (g • x) = -u x := by
        dsimp only [u]
        rw [antipodalToMetricSphere_smul_of_ne_one hg, hψ_odd, padToEuclidean_neg]
      simp only [f, hu_smul, norm_neg, smul_neg, PiLp.neg_apply]
  exact no_antipodal_map_sphere_succ r f hf_cont hf_anti

/-- **Classical Borsuk–Ulam coincidence theorem**: for all `r, m : ℕ` with `m ≤ r`, every
continuous map `φ : S^r → (Fin m → ℝ)` identifies a pair of antipodal points `φ x = φ (-x)`. -/
theorem exists_antipodal_eq_of_continuous_sphere {r m : ℕ} (hm : m ≤ r)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → (Fin m → ℝ)}
    (hφ : Continuous φ) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, φ x = φ (-x) := by
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere hm (ψ := fun y ↦ φ y - φ (-y))
    (hφ.sub (hφ.comp continuous_neg)) (fun y ↦ by rw [neg_neg, neg_sub])
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- Odd-map zero version of the Borsuk–Ulam theorem with codomain `EuclideanSpace ℝ (Fin m)`
(`m ≤ r`). -/
theorem exists_zero_of_continuous_odd_sphere_euclidean {r m : ℕ} (hm : m ≤ r)
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → EuclideanSpace ℝ (Fin m)}
    (hψ_cont : Continuous ψ) (hψ_odd : ∀ x, ψ (-x) = -ψ x) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, ψ x = 0 := by
  let e := EuclideanSpace.equiv (Fin m) ℝ
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere hm (ψ := fun y ↦ e (ψ y))
    (e.continuous.comp hψ_cont) (fun y ↦ by rw [hψ_odd, map_neg])
  exact ⟨x, e.injective (hx.trans (map_zero e).symm)⟩

/-- Coincidence version of the Borsuk–Ulam theorem with codomain `EuclideanSpace ℝ (Fin m)`
(`m ≤ r`). -/
theorem exists_antipodal_eq_of_continuous_sphere_euclidean {r m : ℕ} (hm : m ≤ r)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → EuclideanSpace ℝ (Fin m)}
    (hφ : Continuous φ) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, φ x = φ (-x) := by
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere_euclidean hm (ψ := fun y ↦ φ y - φ (-y))
    (hφ.sub (hφ.comp continuous_neg)) (fun y ↦ by rw [neg_neg, neg_sub])
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- Odd-map zero version of the Borsuk–Ulam theorem into an arbitrary finite-dimensional real
normed space `E` with `Module.finrank ℝ E ≤ r`. -/
theorem exists_zero_of_continuous_odd_sphere_finrank {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ r)
    {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → E}
    (hψ_cont : Continuous ψ) (hψ_odd : ∀ x, ψ (-x) = -ψ x) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, ψ x = 0 := by
  have hfin : Module.finrank ℝ E = Module.finrank ℝ (Fin (Module.finrank ℝ E) → ℝ) := by simp
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := ContinuousLinearEquiv.ofFinrankEq hfin
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere hdim (ψ := fun y ↦ e (ψ y))
    (e.continuous.comp hψ_cont) (fun y ↦ by rw [hψ_odd, map_neg])
  exact ⟨x, e.injective (hx.trans (map_zero e).symm)⟩

/-- Coincidence version of the Borsuk–Ulam theorem into an arbitrary finite-dimensional real
normed space `E` with `Module.finrank ℝ E ≤ r`. -/
theorem exists_antipodal_eq_of_continuous_sphere_finrank {r : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E ≤ r)
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → E}
    (hφ : Continuous φ) :
    ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, φ x = φ (-x) := by
  obtain ⟨x, hx⟩ := exists_zero_of_continuous_odd_sphere_finrank hdim (ψ := fun y ↦ φ y - φ (-y))
    (hφ.sub (hφ.comp continuous_neg)) (fun y ↦ by rw [neg_neg, neg_sub])
  exact ⟨x, sub_eq_zero.mp hx⟩

/-- Dimension sharpness for the Borsuk–Ulam theorem: when `m = r + 1`, the canonical inclusion of
`S^r` into `Fin (r + 1) → ℝ` is continuous and odd, yet has no zero and no antipodal coincidence. -/
theorem exists_continuous_odd_sphere_no_zero_succ (r : ℕ) :
    ∃ ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → (Fin (r + 1) → ℝ),
      Continuous ψ ∧ (∀ x, ψ (-x) = -ψ x) ∧ (∀ x, ψ x ≠ 0) ∧ (∀ x, ψ x ≠ ψ (-x)) := by
  let e := EuclideanSpace.equiv (Fin (r + 1)) ℝ
  have hne : ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1, x.val ≠ 0 := fun x hx0 ↦ by
    have h1 : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property; simp [hx0] at h1
  refine ⟨fun x ↦ e x.val, e.continuous.comp continuous_subtypeVal, fun _ ↦ rfl,
    fun x hx ↦ hne x (e.injective (hx.trans (map_zero e).symm)), fun x hxeq ↦ hne x ?_⟩
  have hneg : x.val = -x.val := e.injective hxeq
  have h2 : (2 : ℝ) • x.val = 0 := by rw [two_smul]; nth_rw 2 [hneg]; exact add_neg_cancel x.val
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end ClassicalBorsukUlam

section SignVectorPoset

namespace SignVec

variable {ι : Type*}

/-- Negation preserves nonzeroness of sign vectors `σ : ι → SignType`. -/
@[simp, grind =]
lemma neg_ne_zero_iff {σ : ι → SignType} : -σ ≠ 0 ↔ σ ≠ 0 :=
  ⟨fun h h0 ↦ h (by simp [h0]), fun h hneg ↦ h (by simpa using congrArg Neg.neg hneg)⟩

/-- Coordinatewise negation on nonzero sign vectors `{σ : ι → SignType // σ ≠ 0}`. -/
instance instInvolutiveNegNonzero : InvolutiveNeg {σ : ι → SignType // σ ≠ 0} where
  neg σ := ⟨-σ.val, neg_ne_zero_iff.mpr σ.property⟩
  neg_neg σ := Subtype.ext (neg_neg σ.val)

@[simp, grind =]
lemma val_neg_nonzero (σ : {σ : ι → SignType // σ ≠ 0}) : (-σ).val = -σ.val := rfl

/-- The componentwise face partial order on sign vectors `ι → SignType`: `FaceLE σ τ` holds when
every nonzero coordinate of `σ` agrees with the corresponding coordinate of `τ`. -/
def FaceLE (σ τ : ι → SignType) : Prop := ∀ i, σ i ≠ 0 → τ i = σ i

lemma faceLE_def (σ τ : ι → SignType) : FaceLE σ τ = ∀ i, σ i ≠ 0 → τ i = σ i := rfl

@[grind =]
lemma faceLE_iff {σ τ : ι → SignType} : FaceLE σ τ ↔ ∀ i, σ i ≠ 0 → τ i = σ i := Iff.rfl

/-- `SignVec.FaceLE` is reflexive. -/
@[refl, simp]
lemma faceLE_refl (σ : ι → SignType) : FaceLE σ σ := fun _ _ ↦ rfl

/-- `SignVec.FaceLE` is transitive. -/
lemma faceLE_trans {σ τ υ : ι → SignType} (h₁ : FaceLE σ τ) (h₂ : FaceLE τ υ) :
    FaceLE σ υ := fun i hi ↦ (h₂ i ((h₁ i hi).symm ▸ hi)).trans (h₁ i hi)

/-- `SignVec.FaceLE` is antisymmetric. -/
lemma faceLE_antisymm {σ τ : ι → SignType} (h₁ : FaceLE σ τ) (h₂ : FaceLE τ σ) : σ = τ := by
  ext i
  by_cases hσ : σ i = 0
  · exact if hτ : τ i = 0 then hσ.trans hτ.symm else h₂ i hτ
  · exact (h₁ i hσ).symm

/-- The zero sign vector lies below every sign vector in `SignVec.FaceLE`. -/
@[simp]
lemma faceLE_zero_left (τ : ι → SignType) : FaceLE 0 τ := fun _ hi ↦ absurd rfl hi

/-- Only the zero sign vector lies below `0` in `SignVec.FaceLE`. -/
@[simp, grind =]
lemma faceLE_zero_right_iff {σ : ι → SignType} : FaceLE σ 0 ↔ σ = 0 :=
  ⟨fun h ↦ funext fun i ↦ by_contra fun hi ↦ hi (h i hi).symm, by rintro rfl; exact faceLE_refl 0⟩

/-- Coordinatewise negation preserves and reflects `SignVec.FaceLE`. -/
@[simp, grind =]
lemma faceLE_neg_iff {σ τ : ι → SignType} : FaceLE (-σ) (-τ) ↔ FaceLE σ τ :=
  ⟨fun h i hi ↦ by simpa [Pi.neg_apply, neg_inj] using h i (by simpa using hi),
   fun h i hi ↦ by simp [h i (by simpa using hi)]⟩

/-- Reindexing along a bijection `e : ι ≃ κ` preserves and reflects `SignVec.FaceLE`. -/
lemma faceLE_comp_equiv {κ : Type*} (e : ι ≃ κ) {σ τ : κ → SignType} :
    FaceLE (σ ∘ e) (τ ∘ e) ↔ FaceLE σ τ :=
  ⟨fun h j hj ↦ by simpa using h (e.symm j) (by simpa using hj), fun h i hi ↦ h (e i) hi⟩

/-- No nonzero sign vector is comparable below its antipode under `SignVec.FaceLE`. -/
lemma not_faceLE_neg_of_ne_zero {σ : ι → SignType} (hσ : σ ≠ 0) : ¬ FaceLE σ (-σ) := fun h ↦
  hσ (funext fun i ↦ by_contra fun hi ↦ hi (SignType.neg_eq_self_iff.mp (h i hi)))

/-- The finite support `{i | σ i ≠ 0}` of a sign vector `σ : ι → SignType`. -/
def signSupport [Fintype ι] (σ : ι → SignType) : Finset ι :=
  Finset.univ.filter fun i ↦ σ i ≠ 0

lemma signSupport_def [Fintype ι] (σ : ι → SignType) :
    signSupport σ = Finset.univ.filter fun i ↦ σ i ≠ 0 := rfl

@[simp, grind =]
lemma mem_signSupport [Fintype ι] {σ : ι → SignType} {i : ι} :
    i ∈ signSupport σ ↔ σ i ≠ 0 := by simp [signSupport]

@[simp, grind =]
lemma signSupport_zero [Fintype ι] : signSupport (0 : ι → SignType) = ∅ := by ext i; simp

@[simp, grind =]
lemma signSupport_neg [Fintype ι] (σ : ι → SignType) : signSupport (-σ) = signSupport σ := by
  ext i; simp

/-- A sign vector has empty support if and only if it is identically zero. -/
lemma signSupport_eq_empty_iff [Fintype ι] {σ : ι → SignType} :
    signSupport σ = ∅ ↔ σ = 0 := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact ⟨fun h ↦ funext fun i ↦ by_contra fun hi ↦ h i (mem_signSupport.mpr hi),
    fun h i hi ↦ (mem_signSupport.mp hi) (h ▸ rfl)⟩

/-- A sign vector has nonempty support if and only if it is nonzero. -/
lemma signSupport_nonempty_iff [Fintype ι] {σ : ι → SignType} :
    (signSupport σ).Nonempty ↔ σ ≠ 0 := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, signSupport_eq_empty_iff]

/-- If `FaceLE σ τ`, then the support of `σ` is contained in the support of `τ`. -/
lemma signSupport_subset_of_faceLE [Fintype ι] {σ τ : ι → SignType} (h : FaceLE σ τ) :
    signSupport σ ⊆ signSupport τ := fun i hi ↦
  mem_signSupport.mpr ((h i (mem_signSupport.mp hi)).symm ▸ mem_signSupport.mp hi)

/-- If `FaceLE σ τ`, then `(signSupport σ).card ≤ (signSupport τ).card`. -/
lemma card_signSupport_le_of_faceLE [Fintype ι] {σ τ : ι → SignType} (h : FaceLE σ τ) :
    (signSupport σ).card ≤ (signSupport τ).card :=
  Finset.card_le_card (signSupport_subset_of_faceLE h)

/-- Two comparable sign vectors with equal support cardinalities must be equal. -/
lemma eq_of_faceLE_of_card_signSupport_eq [Fintype ι] {σ τ : ι → SignType} (h : FaceLE σ τ)
    (hc : (signSupport σ).card = (signSupport τ).card) : σ = τ := by
  have hsub := Finset.eq_of_subset_of_card_le (signSupport_subset_of_faceLE h) hc.ge
  ext i
  by_cases hσ : σ i = 0
  · exact if hτ : τ i = 0 then hσ.trans hτ.symm
      else absurd hσ (mem_signSupport.mp (hsub ▸ mem_signSupport.mpr hτ))
  · exact (h i hσ).symm

/-- A strict comparability `FaceLE σ τ` with `σ ≠ τ` strictly increases support cardinality. -/
lemma card_signSupport_lt_of_faceLE_of_ne [Fintype ι] {σ τ : ι → SignType} (h : FaceLE σ τ)
    (hne : σ ≠ τ) : (signSupport σ).card < (signSupport τ).card :=
  lt_of_le_of_ne (card_signSupport_le_of_faceLE h) fun hc ↦
    hne (eq_of_faceLE_of_card_signSupport_eq h hc)

/-- Coerce a sign vector `σ : ι → SignType` coordinatewise into `ι → ℤ`. -/
def toInt (σ : ι → SignType) : ι → ℤ := fun i ↦ (σ i : ℤ)

lemma toInt_def (σ : ι → SignType) : toInt σ = fun i ↦ (σ i : ℤ) := rfl

@[simp, grind =]
lemma toInt_apply (σ : ι → SignType) (i : ι) : toInt σ i = (σ i : ℤ) := rfl

@[simp, grind =]
lemma toInt_zero : toInt (0 : ι → SignType) = 0 := rfl

@[simp, grind =]
lemma toInt_neg (σ : ι → SignType) : toInt (-σ) = -toInt σ := by ext i; simp [toInt]

/-- Every coordinate of `toInt σ` belongs to `{-1, 0, 1}`. -/
lemma toInt_mem (σ : ι → SignType) (i : ι) : toInt σ i ∈ ({-1, 0, 1} : Set ℤ) := by
  rcases SignType.trichotomy (σ i) with h | h | h <;> simp [toInt, h]

/-- Convert an integer vector `v : ι → ℤ` to a sign vector coordinatewise via `SignType.sign`. -/
def ofInt (v : ι → ℤ) : ι → SignType := fun i ↦ SignType.sign (v i)

lemma ofInt_def (v : ι → ℤ) : ofInt v = fun i ↦ SignType.sign (v i) := rfl

@[simp, grind =]
lemma ofInt_apply (v : ι → ℤ) (i : ι) : ofInt v i = SignType.sign (v i) := rfl

@[simp, grind =]
lemma ofInt_zero : ofInt (0 : ι → ℤ) = 0 := by ext i; simp [ofInt]

@[simp, grind =]
lemma ofInt_toInt (σ : ι → SignType) : ofInt (toInt σ) = σ := by
  ext i; rcases SignType.trichotomy (σ i) with h | h | h <;> simp [ofInt, toInt, h]

lemma toInt_ofInt {v : ι → ℤ} (hv : ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) :
    toInt (ofInt v) = v := by
  ext i
  have hi := hv i; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
  rcases hi with h | h | h <;> simp [toInt, ofInt, h]

/-- `FaceLE σ τ` holds if and only if every nonzero coordinate of `toInt σ` agrees with
`toInt τ`. -/
lemma faceLE_iff_toInt {σ τ : ι → SignType} :
    FaceLE σ τ ↔ ∀ i, toInt σ i ≠ 0 → toInt τ i = toInt σ i := by
  refine ⟨fun h i hi ↦ by simp [toInt, h i fun h0 ↦ hi (by simp [toInt, h0])], fun h i hi ↦ ?_⟩
  have hσ : toInt σ i ≠ 0 := by
    rcases SignType.trichotomy (σ i) with h' | h' | h' <;> simp_all [toInt]
  have heq := h i hσ
  rcases SignType.trichotomy (σ i) with h1 | h1 | h1 <;>
    rcases SignType.trichotomy (τ i) with h2 | h2 | h2 <;> simp [toInt, h1, h2] at heq ⊢

/-- Explicit equivalence between `ι → SignType` and integer vectors taking values in
`{-1, 0, 1}`. -/
def intSignVecEquiv (ι : Type*) :
    (ι → SignType) ≃ {v : ι → ℤ // ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)} where
  toFun σ := ⟨toInt σ, toInt_mem σ⟩
  invFun v := ofInt v.val
  left_inv σ := ofInt_toInt σ
  right_inv v := Subtype.ext (toInt_ofInt v.property)

@[simp, grind =]
lemma intSignVecEquiv_apply (σ : ι → SignType) : (intSignVecEquiv ι σ).val = toInt σ := rfl

@[simp, grind =]
lemma intSignVecEquiv_symm_apply (v : {v : ι → ℤ // ∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)}) :
    (intSignVecEquiv ι).symm v = ofInt v.val := rfl

/-- Explicit equivalence between nonzero sign vectors `{σ : ι → SignType // σ ≠ 0}` and nonzero
`{-1, 0, 1}`-valued integer vectors. -/
def nonzeroIntSignVecEquiv (ι : Type*) :
    {σ : ι → SignType // σ ≠ 0} ≃
      {v : ι → ℤ // (∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) ∧ v ≠ 0} where
  toFun σ := ⟨toInt σ.val, toInt_mem σ.val, fun h0 ↦ σ.property (by simpa using congrArg ofInt h0)⟩
  invFun v := ⟨ofInt v.val, fun h0 ↦ v.property.2
      (by simpa [toInt_ofInt v.property.1] using congrArg toInt h0)⟩
  left_inv σ := Subtype.ext (ofInt_toInt σ.val)
  right_inv v := Subtype.ext (toInt_ofInt v.property.1)

@[simp, grind =]
lemma nonzeroIntSignVecEquiv_apply (σ : {σ : ι → SignType // σ ≠ 0}) :
    (nonzeroIntSignVecEquiv ι σ).val = toInt σ.val := rfl

@[simp, grind =]
lemma nonzeroIntSignVecEquiv_symm_apply
    (v : {v : ι → ℤ // (∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) ∧ v ≠ 0}) :
    ((nonzeroIntSignVecEquiv ι).symm v).val = ofInt v.val := rfl

/-- Non-vacuity witness for `SignVec.FaceLE` on `Fin 2`: a strict comparable pair of nonzero sign
vectors. -/
theorem exists_faceLE_witness :
    ∃ σ τ : Fin 2 → SignType, σ ≠ 0 ∧ σ ≠ τ ∧ FaceLE σ τ :=
  ⟨![1, 0], ![1, -1], fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 1,
   fun i hi ↦ by
     fin_cases i
     · rfl
     · exact absurd rfl hi⟩

/-- Non-tautology witness for `SignVec.FaceLE` on `Fin 2`: a pair of nonzero sign vectors that are
not comparable. -/
theorem exists_not_faceLE_witness :
    ∃ σ τ : Fin 2 → SignType, σ ≠ 0 ∧ τ ≠ 0 ∧ ¬ FaceLE σ τ :=
  ⟨![1, 0], ![-1, 0], fun h ↦ by simpa using congrFun h 0, fun h ↦ by simpa using congrFun h 0,
   fun h ↦ by have h0 := h 0 (by simp); simp at h0⟩

end SignVec

end SignVectorPoset

section OctahedralWeights

variable {ι : Type*} [Fintype ι]

/-- For a nonzero sign vector `σ : ι → SignType` and `x : ι → ℝ`, the minimum signed coordinate
`min_{i : σ i ≠ 0} (σ i : ℝ) * x i`. -/
def octahedralMinPos (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) : ℝ :=
  (SignVec.signSupport σ).inf' (SignVec.signSupport_nonempty_iff.mpr hσ) fun i ↦ (σ i : ℝ) * x i

lemma octahedralMinPos_def (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) :
    octahedralMinPos σ hσ x =
      (SignVec.signSupport σ).inf' (SignVec.signSupport_nonempty_iff.mpr hσ)
        fun i ↦ (σ i : ℝ) * x i := rfl

/-- For a sign vector `σ : ι → SignType` and `x : ι → ℝ`, the maximum absolute value `|x i|` over
the zero coordinates `σ i = 0`, clamped below at `0`. -/
noncomputable def octahedralMaxZero (σ : ι → SignType) (x : ι → ℝ) : ℝ :=
  if hZ : (Finset.univ.filter fun i : ι ↦ σ i = 0).Nonempty then
    (Finset.univ.filter fun i : ι ↦ σ i = 0).sup' hZ fun i ↦ |x i|
  else 0

lemma octahedralMaxZero_def (σ : ι → SignType) (x : ι → ℝ) :
    octahedralMaxZero σ x =
      if hZ : (Finset.univ.filter fun i : ι ↦ σ i = 0).Nonempty then
        (Finset.univ.filter fun i : ι ↦ σ i = 0).sup' hZ fun i ↦ |x i|
      else 0 := rfl

/-- The continuous nonnegative tent-threshold weight associated with a nonzero sign vector `σ` at
`x : ι → ℝ`, defined as `max 0 (octahedralMinPos σ hσ x - octahedralMaxZero σ x)`. -/
noncomputable def octahedralWeight (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) : ℝ :=
  max 0 (octahedralMinPos σ hσ x - octahedralMaxZero σ x)

lemma octahedralWeight_def (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) :
    octahedralWeight σ hσ x = max 0 (octahedralMinPos σ hσ x - octahedralMaxZero σ x) := rfl

/-- `octahedralMinPos σ hσ` is continuous in `x : ι → ℝ`. -/
lemma continuous_octahedralMinPos (σ : ι → SignType) (hσ : σ ≠ 0) :
    Continuous (octahedralMinPos σ hσ) :=
  Continuous.finset_inf'_apply (SignVec.signSupport_nonempty_iff.mpr hσ) fun i _ ↦
    continuous_const.mul (continuous_apply i)

/-- `octahedralMaxZero σ` is continuous in `x : ι → ℝ`. -/
lemma continuous_octahedralMaxZero (σ : ι → SignType) : Continuous (octahedralMaxZero σ) := by
  by_cases hZ : (Finset.univ.filter fun i : ι ↦ σ i = 0).Nonempty
  · have hEq : octahedralMaxZero σ = fun x ↦
        (Finset.univ.filter fun i : ι ↦ σ i = 0).sup' hZ fun i ↦ |x i| := by
      ext x; simp [octahedralMaxZero, hZ]
    rw [hEq]
    exact Continuous.finset_sup'_apply hZ fun i _ ↦ continuous_abs.comp (continuous_apply i)
  · have hEq : octahedralMaxZero σ = fun _ ↦ 0 := by ext x; simp [octahedralMaxZero, hZ]
    rw [hEq]; exact continuous_const

/-- `octahedralWeight σ hσ` is continuous in `x : ι → ℝ`. -/
lemma continuous_octahedralWeight (σ : ι → SignType) (hσ : σ ≠ 0) :
    Continuous (octahedralWeight σ hσ) :=
  continuous_const.max ((continuous_octahedralMinPos σ hσ).sub (continuous_octahedralMaxZero σ))

/-- `octahedralMaxZero σ x` is always nonnegative. -/
lemma octahedralMaxZero_nonneg (σ : ι → SignType) (x : ι → ℝ) : 0 ≤ octahedralMaxZero σ x := by
  by_cases hZ : (Finset.univ.filter fun i : ι ↦ σ i = 0).Nonempty
  · simp only [octahedralMaxZero, hZ, ↓reduceDIte]
    obtain ⟨i, hi⟩ := hZ; exact (abs_nonneg (x i)).trans (Finset.le_sup' (fun j ↦ |x j|) hi)
  · simp only [octahedralMaxZero, hZ, ↓reduceDIte, le_refl]

/-- Every zero coordinate `σ i = 0` satisfies `|x i| ≤ octahedralMaxZero σ x`. -/
lemma abs_le_octahedralMaxZero_of_eq_zero {σ : ι → SignType} {x : ι → ℝ} {i : ι}
    (hi : σ i = 0) : |x i| ≤ octahedralMaxZero σ x := by
  have hmem : i ∈ Finset.univ.filter fun j : ι ↦ σ j = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have hZ : (Finset.univ.filter fun j : ι ↦ σ j = 0).Nonempty := ⟨i, hmem⟩
  simp only [octahedralMaxZero, hZ, ↓reduceDIte]; exact Finset.le_sup' (fun j ↦ |x j|) hmem

/-- Every nonzero coordinate `σ i ≠ 0` satisfies `octahedralMinPos σ hσ x ≤ (σ i : ℝ) * x i`. -/
lemma octahedralMinPos_le_of_ne_zero {σ : ι → SignType} (hσ : σ ≠ 0) {x : ι → ℝ} {i : ι}
    (hi : σ i ≠ 0) : octahedralMinPos σ hσ x ≤ (σ i : ℝ) * x i :=
  Finset.inf'_le (fun j ↦ (σ j : ℝ) * x j) (SignVec.mem_signSupport.mpr hi)

/-- Simultaneous negation of `σ` and `x` leaves `octahedralMinPos` unchanged. -/
@[simp, grind =]
lemma octahedralMinPos_neg (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) :
    octahedralMinPos (-σ) (SignVec.neg_ne_zero_iff.mpr hσ) (-x) = octahedralMinPos σ hσ x := by
  unfold octahedralMinPos
  refine Finset.inf'_congr (SignVec.signSupport_nonempty_iff.mpr (SignVec.neg_ne_zero_iff.mpr hσ))
    (SignVec.signSupport_neg σ) fun i _ ↦ by simp [Pi.neg_apply]

/-- Simultaneous negation of `σ` and `x` leaves `octahedralMaxZero` unchanged. -/
@[simp, grind =]
lemma octahedralMaxZero_neg (σ : ι → SignType) (x : ι → ℝ) :
    octahedralMaxZero (-σ) (-x) = octahedralMaxZero σ x := by
  have hZeq : (Finset.univ.filter fun i : ι ↦ (-σ) i = 0) =
      Finset.univ.filter fun i : ι ↦ σ i = 0 := by ext i; simp
  unfold octahedralMaxZero
  by_cases hZ : (Finset.univ.filter fun i : ι ↦ σ i = 0).Nonempty
  · have hZ' : (Finset.univ.filter fun i : ι ↦ (-σ) i = 0).Nonempty := hZeq.symm ▸ hZ
    simp only [hZ, hZ', ↓reduceDIte]; exact Finset.sup'_congr hZ' hZeq fun i _ ↦ by simp
  · have hZ' : ¬ (Finset.univ.filter fun i : ι ↦ (-σ) i = 0).Nonempty := hZeq.symm ▸ hZ
    simp only [hZ, hZ', ↓reduceDIte]

/-- `octahedralWeight` is everywhere nonnegative. -/
lemma octahedralWeight_nonneg (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) :
    0 ≤ octahedralWeight σ hσ x := le_max_left _ _

/-- Simultaneous negation of `σ` and `x` leaves `octahedralWeight` unchanged. -/
@[simp, grind =]
lemma octahedralWeight_neg (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) :
    octahedralWeight (-σ) (SignVec.neg_ne_zero_iff.mpr hσ) (-x) = octahedralWeight σ hσ x := by
  rw [octahedralWeight, octahedralWeight, octahedralMinPos_neg, octahedralMaxZero_neg]

/-- `octahedralWeight σ hσ x` is strictly positive if and only if
`octahedralMaxZero σ x < octahedralMinPos σ hσ x`. -/
lemma octahedralWeight_pos_iff (σ : ι → SignType) (hσ : σ ≠ 0) (x : ι → ℝ) :
    0 < octahedralWeight σ hσ x ↔ octahedralMaxZero σ x < octahedralMinPos σ hσ x := by
  simp [octahedralWeight, sub_pos]

/-- Every nonzero vector `x : ι → ℝ` admits an active nonzero sign vector `σ` with
`0 < octahedralWeight σ hσ x`. -/
lemma exists_octahedralWeight_pos {x : ι → ℝ} (hx : x ≠ 0) :
    ∃ (σ : ι → SignType) (hσ : σ ≠ 0), 0 < octahedralWeight σ hσ x := by
  classical
  have hne_i : ∃ i₀ : ι, x i₀ ≠ 0 := by by_contra! hall; exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne_i
  have huniv : (Finset.univ : Finset ι).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  let M : ℝ := Finset.univ.sup' huniv fun i ↦ |x i|
  have hM_pos : 0 < M :=
    lt_of_lt_of_le (abs_pos.mpr hi₀) (Finset.le_sup' (fun i ↦ |x i|) (Finset.mem_univ i₀))
  let σ : ι → SignType := fun i ↦ if |x i| = M then (if 0 ≤ x i then 1 else -1) else 0
  have hσ : σ ≠ 0 := by
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' huniv fun i ↦ |x i|
    have hjM : |x j| = M := hj.symm
    intro h0; have hσj := congrFun h0 j
    simp only [σ, hjM, ↓reduceIte, Pi.zero_apply] at hσj; split_ifs at hσj
  refine ⟨σ, hσ, (octahedralWeight_pos_iff σ hσ x).mpr ?_⟩
  have hmin : M ≤ octahedralMinPos σ hσ x := by
    rw [octahedralMinPos, Finset.le_inf'_iff]; intro i hi
    have hσi : σ i ≠ 0 := SignVec.mem_signSupport.mp hi
    have habs : |x i| = M := by by_contra hne; exact hσi (by simp [σ, hne])
    by_cases hpos : 0 ≤ x i <;> simp only [σ, habs, hpos, ↓reduceIte, SignType.coe_one, one_mul,
      SignType.coe_neg_one, neg_one_mul]
    · rw [← abs_of_nonneg hpos, habs]
    · rw [← abs_of_neg (lt_of_not_ge hpos), habs]
  have hmax : octahedralMaxZero σ x < M := by
    by_cases hZ : (Finset.univ.filter fun i : ι ↦ σ i = 0).Nonempty
    · simp only [octahedralMaxZero, hZ, ↓reduceDIte, Finset.sup'_lt_iff]; intro i hi
      have hσi : σ i = 0 := (Finset.mem_filter.mp hi).2
      refine lt_of_le_of_ne (Finset.le_sup' (fun j ↦ |x j|) (Finset.mem_univ i)) fun heq ↦ ?_
      simp only [σ, heq, ↓reduceIte] at hσi; split_ifs at hσi
    · simp only [octahedralMaxZero, hZ, ↓reduceDIte]; exact hM_pos
  exact lt_of_lt_of_le hmax hmin

private lemma faceLE_of_octahedralWeight_pos_of_le {σ τ : ι → SignType} {hσ : σ ≠ 0} {hτ : τ ≠ 0}
    {x : ι → ℝ} (hwσ : 0 < octahedralWeight σ hσ x) (hwτ : 0 < octahedralWeight τ hτ x)
    (hmax : octahedralMaxZero τ x ≤ octahedralMaxZero σ x) : SignVec.FaceLE σ τ := by
  intro i hi
  have hminσ := (octahedralWeight_pos_iff σ hσ x).mp hwσ
  have hminτ := (octahedralWeight_pos_iff τ hτ x).mp hwτ
  have hσ_mul : octahedralMaxZero σ x < (σ i : ℝ) * x i :=
    lt_of_lt_of_le hminσ (octahedralMinPos_le_of_ne_zero hσ hi)
  have hσ_pos : 0 < (σ i : ℝ) * x i := lt_of_le_of_lt (octahedralMaxZero_nonneg σ x) hσ_mul
  have hτ_ne : τ i ≠ 0 := fun hτ0 ↦ by
    have habs_eq : (σ i : ℝ) * x i = |x i| := by
      rcases SignType.trichotomy (σ i) with h | h | h
      · rw [h, SignType.coe_neg_one, neg_one_mul] at hσ_pos ⊢; exact (abs_of_neg (by linarith)).symm
      · exact absurd h hi
      · rw [h, SignType.coe_one, one_mul] at hσ_pos ⊢; exact (abs_of_pos hσ_pos).symm
    have hle := abs_le_octahedralMaxZero_of_eq_zero (x := x) hτ0; linarith
  have hτ_pos : 0 < (τ i : ℝ) * x i :=
    lt_of_le_of_lt (octahedralMaxZero_nonneg τ x)
      (lt_of_lt_of_le hminτ (octahedralMinPos_le_of_ne_zero hτ hτ_ne))
  rcases SignType.trichotomy (σ i) with h1 | h1 | h1 <;>
    rcases SignType.trichotomy (τ i) with h2 | h2 | h2 <;>
    simp_all <;> linarith

/-- Any two nonzero sign vectors with strictly positive `octahedralWeight` at the same point
`x : ι → ℝ` are comparable under `SignVec.FaceLE`. -/
lemma faceLE_or_faceLE_of_octahedralWeight_pos {σ τ : ι → SignType} {hσ : σ ≠ 0} {hτ : τ ≠ 0}
    {x : ι → ℝ} (hwσ : 0 < octahedralWeight σ hσ x) (hwτ : 0 < octahedralWeight τ hτ x) :
    SignVec.FaceLE σ τ ∨ SignVec.FaceLE τ σ := by
  rcases le_total (octahedralMaxZero τ x) (octahedralMaxZero σ x) with h | h
  · exact Or.inl (faceLE_of_octahedralWeight_pos_of_le hwσ hwτ h)
  · exact Or.inr (faceLE_of_octahedralWeight_pos_of_le hwτ hwσ h)

end OctahedralWeights

section OctahedralTucker

/-- **Octahedral Tucker Lemma (`Fin (r + 1)`)**: every antipodal labeling of nonzero sign vectors
on `Fin (r + 1)` with nonzero integer labels of magnitude at most `r` admits a comparable pair
`σ ⪯ τ` with complementary labels `lam σ = -lam τ`. -/
theorem octahedral_tucker_succ (r : ℕ)
    (lam : {σ : Fin (r + 1) → SignType // σ ≠ 0} → ℤ)
    (hodd : ∀ σ, lam (-σ) = -lam σ)
    (hne : ∀ σ, lam σ ≠ 0)
    (hle : ∀ σ, (lam σ).natAbs ≤ r) :
    ∃ σ τ : {σ : Fin (r + 1) → SignType // σ ≠ 0},
      SignVec.FaceLE σ.val τ.val ∧ lam σ = -lam τ := by
  classical
  let ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 → (Fin r → ℝ) := fun x j ↦
    ∑ σ : {σ : Fin (r + 1) → SignType // σ ≠ 0},
      if (lam σ).natAbs = j.val + 1 then
        (SignType.sign (lam σ) : ℝ) * octahedralWeight σ.val σ.property (fun i ↦ x.val i)
      else 0
  have hψ_cont : Continuous ψ := by
    refine continuous_pi fun j ↦ continuous_finsetSum _ fun σ _ ↦ ?_
    by_cases hkj : (lam σ).natAbs = j.val + 1
    · simp only [hkj, ↓reduceIte]
      have hx_cont : Continuous fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (r + 1))) 1 ↦
          fun i : Fin (r + 1) ↦ x.val i :=
        continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous.comp continuous_subtypeVal
      exact continuous_const.mul ((continuous_octahedralWeight σ.val σ.property).comp hx_cont)
    · simp only [hkj, ↓reduceIte]; exact continuous_const
  have hψ_odd : ∀ x, ψ (-x) = -ψ x := by
    intro x; ext j
    simp only [ψ, Pi.neg_apply, ← Finset.sum_neg_distrib]
    refine (Fintype.sum_equiv (Equiv.neg _) _ _ fun σ ↦ ?_).symm
    have hnat : (lam (-σ)).natAbs = (lam σ).natAbs := by rw [hodd, Int.natAbs_neg]
    have hsgn : (SignType.sign (lam (-σ)) : ℝ) = -(SignType.sign (lam σ) : ℝ) := by
      rw [hodd, Left.sign_neg, SignType.coe_neg]
    have hw : octahedralWeight (-σ).val (-σ).property (fun i ↦ (-x).val i) =
        octahedralWeight σ.val σ.property (fun i ↦ x.val i) := by
      change octahedralWeight (-σ.val) (SignVec.neg_ne_zero_iff.mpr σ.property)
        (-(fun i ↦ x.val i)) = _
      exact octahedralWeight_neg σ.val σ.property _
    simp only [Equiv.neg_apply, hnat, hsgn, hw]
    split_ifs <;> ring
  obtain ⟨x, hx0⟩ := exists_zero_of_continuous_odd_sphere (le_refl r) hψ_cont hψ_odd
  have hx_ne : (fun i : Fin (r + 1) ↦ x.val i) ≠ 0 := fun h0 ↦ by
    have hvec : x.val = 0 := by ext i; exact congrFun h0 i
    have hnorm : ‖x.val‖ = 1 := mem_sphere_zero_iff_norm.mp x.property; simp [hvec] at hnorm
  obtain ⟨σ₀_val, hσ₀_ne, hw₀⟩ := exists_octahedralWeight_pos hx_ne
  let σ₀ : {σ : Fin (r + 1) → SignType // σ ≠ 0} := ⟨σ₀_val, hσ₀_ne⟩
  have hk_pos : 0 < (lam σ₀).natAbs := Int.natAbs_pos.mpr (hne σ₀)
  have hk_le : (lam σ₀).natAbs ≤ r := hle σ₀
  let j : Fin r := ⟨(lam σ₀).natAbs - 1, by omega⟩
  have hj_eq : j.val + 1 = (lam σ₀).natAbs := by dsimp only [j]; omega
  have hcomp : ∃ τ : {σ : Fin (r + 1) → SignType // σ ≠ 0},
      0 < octahedralWeight τ.val τ.property (fun i ↦ x.val i) ∧ lam τ = -lam σ₀ := by
    by_contra! hno
    have hψj : (SignType.sign (lam σ₀) : ℝ) * ψ x j = 0 := by
      rw [congrFun hx0 j, Pi.zero_apply, mul_zero]
    have hsum_eq : (SignType.sign (lam σ₀) : ℝ) * ψ x j =
        ∑ σ : {σ : Fin (r + 1) → SignType // σ ≠ 0},
          if (lam σ).natAbs = j.val + 1 then
            (SignType.sign (lam σ₀) : ℝ) * (SignType.sign (lam σ) : ℝ) *
              octahedralWeight σ.val σ.property (fun i ↦ x.val i)
          else 0 := by
      simp only [ψ, Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ ↦ ?_; split_ifs <;> ring
    have hsgn_sq : (SignType.sign (lam σ₀) : ℝ) * (SignType.sign (lam σ₀) : ℝ) = 1 := by
      rcases lt_trichotomy (lam σ₀) 0 with h | h | h
      · simp [sign_neg h]
      · exact absurd h (hne σ₀)
      · simp [sign_pos h]
    have hsum_pos : 0 < ∑ σ : {σ : Fin (r + 1) → SignType // σ ≠ 0},
        if (lam σ).natAbs = j.val + 1 then
          (SignType.sign (lam σ₀) : ℝ) * (SignType.sign (lam σ) : ℝ) *
            octahedralWeight σ.val σ.property (fun i ↦ x.val i)
        else 0 := by
      refine Finset.sum_pos' (fun σ _ ↦ ?_) ⟨σ₀, Finset.mem_univ σ₀, ?_⟩
      · by_cases hkj : (lam σ).natAbs = j.val + 1
        · simp only [hkj, ↓reduceIte]
          by_cases hw : 0 < octahedralWeight σ.val σ.property (fun i ↦ x.val i)
          · rw [(Int.natAbs_eq_natAbs_iff.mp (hkj.trans hj_eq)).resolve_right (hno σ hw),
              hsgn_sq, one_mul]
            exact hw.le
          · rw [le_antisymm (not_lt.mp hw) (octahedralWeight_nonneg σ.val σ.property _), mul_zero]
        · simp [hkj]
      · simp only [hj_eq, ↓reduceIte, hsgn_sq, one_mul]; exact hw₀
    linarith
  obtain ⟨τ, hwτ, hlamτ⟩ := hcomp
  rcases faceLE_or_faceLE_of_octahedralWeight_pos hw₀ hwτ with hle₁ | hle₂
  · exact ⟨σ₀, τ, hle₁, by rw [hlamτ, neg_neg]⟩
  · exact ⟨τ, σ₀, hle₂, hlamτ⟩

/-- **Octahedral Tucker Lemma (general finite index type)**: for any nonempty finite type `ι` and
antipodal nonzero labeling `lam : {σ : ι → SignType // σ ≠ 0} → ℤ` with magnitude at most
`Fintype.card ι - 1`, there exist nonzero sign vectors `σ, τ` with `SignVec.FaceLE σ.1 τ.1` and
`lam σ = -lam τ`. -/
theorem octahedral_tucker {ι : Type*} [Fintype ι] [Nonempty ι]
    (lam : {σ : ι → SignType // σ ≠ 0} → ℤ)
    (hodd : ∀ σ, lam (-σ) = -lam σ) (hne : ∀ σ, lam σ ≠ 0)
    (hle : ∀ σ, (lam σ).natAbs ≤ Fintype.card ι - 1) :
    ∃ σ τ : {σ : ι → SignType // σ ≠ 0}, SignVec.FaceLE σ.val τ.val ∧ lam σ = -lam τ := by
  have hpos : 0 < Fintype.card ι := Fintype.card_pos
  let r : ℕ := Fintype.card ι - 1
  have hcard : Fintype.card ι = r + 1 := by omega
  let e : ι ≃ Fin (r + 1) := (Fintype.equivFin ι).trans (finCongr hcard)
  let lift : {σ : Fin (r + 1) → SignType // σ ≠ 0} → {σ : ι → SignType // σ ≠ 0} := fun σ ↦
    ⟨σ.val ∘ e, fun h0 ↦ σ.property (funext fun j ↦ by simpa using congrFun h0 (e.symm j))⟩
  have hlift_neg : ∀ σ, lift (-σ) = -lift σ := fun _ ↦ Subtype.ext rfl
  obtain ⟨σ, τ, hface, hlam⟩ := octahedral_tucker_succ r (fun σ ↦ lam (lift σ))
    (fun σ ↦ by rw [hlift_neg, hodd]) (fun σ ↦ hne (lift σ)) (fun σ ↦ hle (lift σ))
  exact ⟨lift σ, lift τ, (SignVec.faceLE_comp_equiv e).mpr hface, hlam⟩

/-- **Octahedral Tucker Lemma on `Fin N`**: for `1 ≤ N`, every antipodal nonzero integer labeling
of nonzero sign vectors on `Fin N` with `(lam σ).natAbs ≤ N - 1` admits a comparable complementary
pair. -/
theorem octahedral_tucker_fin {N : ℕ} (hN : 1 ≤ N)
    (lam : {σ : Fin N → SignType // σ ≠ 0} → ℤ)
    (hodd : ∀ σ, lam (-σ) = -lam σ) (hne : ∀ σ, lam σ ≠ 0)
    (hle : ∀ σ, (lam σ).natAbs ≤ N - 1) :
    ∃ σ τ : {σ : Fin N → SignType // σ ≠ 0}, SignVec.FaceLE σ.val τ.val ∧ lam σ = -lam τ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact octahedral_tucker lam hodd hne (fun σ ↦ by simpa using hle σ)

/-- **Octahedral Tucker Lemma on `Fin N` (`1 ≤ |lam σ| ≤ N - 1` form)**: matching the label range
`{±1, ..., ±(N - 1)}` directly in `ℤ`. -/
theorem octahedral_tucker_fin_abs {N : ℕ} (hN : 1 ≤ N)
    (lam : {σ : Fin N → SignType // σ ≠ 0} → ℤ)
    (hodd : ∀ σ, lam (-σ) = -lam σ) (hrange : ∀ σ, 1 ≤ |lam σ| ∧ |lam σ| ≤ (N : ℤ) - 1) :
    ∃ σ τ : {σ : Fin N → SignType // σ ≠ 0}, SignVec.FaceLE σ.val τ.val ∧ lam σ = -lam τ := by
  refine octahedral_tucker_fin hN lam hodd (fun σ h0 ↦ ?_) fun σ ↦ ?_
  · have h1 := (hrange σ).1; simp [h0] at h1
  · have h2 : ((lam σ).natAbs : ℤ) ≤ (N : ℤ) - 1 := by
      simpa [Int.natCast_natAbs] using (hrange σ).2
    omega

/-- **Octahedral Tucker Lemma for integer sign vectors `{-1, 0, 1}^N \ {0}`**: direct counterpart
expressed on nonzero `{-1, 0, 1}`-valued functions `Fin N → ℤ`. -/
theorem octahedral_tucker_int_fin {N : ℕ} (hN : 1 ≤ N)
    (lam : {v : Fin N → ℤ // (∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) ∧ v ≠ 0} → ℤ)
    (hodd : ∀ v : {v : Fin N → ℤ // (∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) ∧ v ≠ 0},
      ∀ hv : (∀ i, (-v.val) i ∈ ({-1, 0, 1} : Set ℤ)) ∧ -v.val ≠ 0, lam ⟨-v.val, hv⟩ = -lam v)
    (hne : ∀ v, lam v ≠ 0) (hle : ∀ v, (lam v).natAbs ≤ N - 1) :
    ∃ u v : {v : Fin N → ℤ // (∀ i, v i ∈ ({-1, 0, 1} : Set ℤ)) ∧ v ≠ 0},
      (∀ i, u.val i ≠ 0 → v.val i = u.val i) ∧ lam u = -lam v := by
  let e := SignVec.nonzeroIntSignVecEquiv (Fin N)
  obtain ⟨σ, τ, hface, hlam⟩ := octahedral_tucker_fin hN (fun σ ↦ lam (e σ))
    (fun σ ↦ by
      have hneg_eq : e (-σ) = ⟨-(e σ).val, ⟨fun i ↦ by
          change (-SignVec.toInt σ.val) i ∈ ({-1, 0, 1} : Set ℤ)
          rw [← SignVec.toInt_neg]; exact SignVec.toInt_mem (-σ.val) i,
        fun h0 ↦ (e σ).property.2 (neg_eq_zero.mp h0)⟩⟩ := Subtype.ext (by simp [e])
      rw [hneg_eq, hodd])
    (fun σ ↦ hne (e σ)) (fun σ ↦ hle (e σ))
  exact ⟨e σ, e τ, SignVec.faceLE_iff_toInt.mp hface, hlam⟩

namespace SignVec

/-- The first-nonzero-coordinate signed labeling on `Fin N`: sends a nonzero sign vector `σ` to
`σ(i) * (i + 1)` where `i` is the minimum index in `signSupport σ`. -/
def firstNonzeroLabel {N : ℕ} (σ : {σ : Fin N → SignType // σ ≠ 0}) : ℤ :=
  let i := (signSupport σ.val).min' (signSupport_nonempty_iff.mpr σ.property)
  (σ.val i : ℤ) * ((i.val : ℤ) + 1)

lemma firstNonzeroLabel_def {N : ℕ} (σ : {σ : Fin N → SignType // σ ≠ 0}) :
    firstNonzeroLabel σ =
      let i := (signSupport σ.val).min' (signSupport_nonempty_iff.mpr σ.property)
      (σ.val i : ℤ) * ((i.val : ℤ) + 1) := rfl

/-- `firstNonzeroLabel` is antipodal (`odd`). -/
@[simp, grind =]
lemma firstNonzeroLabel_neg {N : ℕ} (σ : {σ : Fin N → SignType // σ ≠ 0}) :
    firstNonzeroLabel (-σ) = -firstNonzeroLabel σ := by
  have hsupp : signSupport (-σ).val = signSupport σ.val := signSupport_neg σ.val
  have hmin : (signSupport (-σ).val).min' (signSupport_nonempty_iff.mpr (-σ).property) =
      (signSupport σ.val).min' (signSupport_nonempty_iff.mpr σ.property) :=
    le_antisymm (Finset.min'_le _ _ (by rw [hsupp]; exact Finset.min'_mem _ _))
      (Finset.min'_le _ _ (by rw [← hsupp]; exact Finset.min'_mem _ _))
  dsimp only [firstNonzeroLabel]
  rw [hmin, val_neg_nonzero, Pi.neg_apply, SignType.coe_neg, neg_mul]

/-- The magnitude of `firstNonzeroLabel σ` equals `i + 1`, where `i` is the first nonzero index
of `σ`. -/
lemma natAbs_firstNonzeroLabel {N : ℕ} (σ : {σ : Fin N → SignType // σ ≠ 0}) :
    (firstNonzeroLabel σ).natAbs =
      ((signSupport σ.val).min' (signSupport_nonempty_iff.mpr σ.property)).val + 1 := by
  let i := (signSupport σ.val).min' (signSupport_nonempty_iff.mpr σ.property)
  have hi : σ.val i ≠ 0 := mem_signSupport.mp (Finset.min'_mem _ _)
  have h1 : (σ.val i : ℤ).natAbs = 1 := by
    rcases SignType.trichotomy (σ.val i) with h | h | h <;> simp_all
  dsimp only [firstNonzeroLabel]; rw [Int.natAbs_mul, h1, one_mul]
  exact_mod_cast Int.natAbs_natCast (i.val + 1)

/-- `firstNonzeroLabel` never vanishes. -/
lemma firstNonzeroLabel_ne_zero {N : ℕ} (σ : {σ : Fin N → SignType // σ ≠ 0}) :
    firstNonzeroLabel σ ≠ 0 := fun h0 ↦ by
  have h := natAbs_firstNonzeroLabel σ; rw [h0, Int.natAbs_zero] at h; omega

/-- The label magnitude of `firstNonzeroLabel` on `Fin N` is bounded by `N`. -/
lemma natAbs_firstNonzeroLabel_le {N : ℕ} (σ : {σ : Fin N → SignType // σ ≠ 0}) :
    (firstNonzeroLabel σ).natAbs ≤ N := by
  rw [natAbs_firstNonzeroLabel]
  exact ((signSupport σ.val).min' (signSupport_nonempty_iff.mpr σ.property)).isLt

/-- Under `firstNonzeroLabel`, no comparable pair `FaceLE σ.1 τ.1` receives complementary labels. -/
lemma not_complementary_firstNonzeroLabel {N : ℕ}
    (σ τ : {σ : Fin N → SignType // σ ≠ 0}) (hface : FaceLE σ.val τ.val) :
    firstNonzeroLabel σ ≠ -firstNonzeroLabel τ := fun hcomp ↦ by
  let iσ := (signSupport σ.val).min' (signSupport_nonempty_iff.mpr σ.property)
  let iτ := (signSupport τ.val).min' (signSupport_nonempty_iff.mpr τ.property)
  have hi_eq : iσ = iτ := by
    apply Fin.ext
    have h1 := natAbs_firstNonzeroLabel σ; have h2 := natAbs_firstNonzeroLabel τ
    have habs : (firstNonzeroLabel σ).natAbs = (firstNonzeroLabel τ).natAbs := by
      rw [hcomp, Int.natAbs_neg]
    change (firstNonzeroLabel σ).natAbs = iσ.val + 1 at h1
    change (firstNonzeroLabel τ).natAbs = iτ.val + 1 at h2
    omega
  have hagree : τ.val iτ = σ.val iσ := by
    rw [← hi_eq]; exact hface iσ (mem_signSupport.mp (Finset.min'_mem _ _))
  have heq : firstNonzeroLabel τ = firstNonzeroLabel σ := by
    dsimp only [firstNonzeroLabel]
    change (τ.val iτ : ℤ) * ((iτ.val : ℤ) + 1) = (σ.val iσ : ℤ) * ((iσ.val : ℤ) + 1)
    rw [hagree, hi_eq]
  rw [heq] at hcomp
  exact firstNonzeroLabel_ne_zero σ (by omega)

end SignVec

/-- Concrete `N = 2` non-vacuity witness for `octahedral_tucker_fin`: an explicit antipodal
`{±1}`-labeling on nonzero sign vectors of `Fin 2` together with a complementary comparable pair. -/
theorem exists_octahedral_tucker_fin_two_witness :
    ∃ lam : {σ : Fin 2 → SignType // σ ≠ 0} → ℤ,
      (∀ σ, lam (-σ) = -lam σ) ∧ (∀ σ, lam σ ≠ 0) ∧ (∀ σ, (lam σ).natAbs ≤ 2 - 1) ∧
        ∃ σ τ : {σ : Fin 2 → SignType // σ ≠ 0}, SignVec.FaceLE σ.val τ.val ∧ lam σ = -lam τ := by
  let lam : {σ : Fin 2 → SignType // σ ≠ 0} → ℤ := fun σ ↦
    (SignType.sign (SignVec.firstNonzeroLabel σ) : ℤ)
  have hodd : ∀ σ, lam (-σ) = -lam σ := fun σ ↦ by
    dsimp only [lam]; rw [SignVec.firstNonzeroLabel_neg, Left.sign_neg, SignType.coe_neg]
  have hne : ∀ σ, lam σ ≠ 0 := fun σ ↦ by
    dsimp only [lam]
    rcases lt_trichotomy (SignVec.firstNonzeroLabel σ) 0 with h | h | h
    · simp [sign_neg h]
    · exact absurd h (SignVec.firstNonzeroLabel_ne_zero σ)
    · simp [sign_pos h]
  have hle : ∀ σ, (lam σ).natAbs ≤ 2 - 1 := fun σ ↦ by
    dsimp only [lam]
    rcases SignType.trichotomy (SignType.sign (SignVec.firstNonzeroLabel σ)) with h | h | h <;>
      simp [h]
  exact ⟨lam, hodd, hne, hle, octahedral_tucker_fin (by omega) lam hodd hne hle⟩

/-- Label-bound sharpness for the Octahedral Tucker Lemma: for every `N : ℕ`, relaxing the
magnitude bound from `N - 1` to `N` admits an antipodal nonzero labeling (`firstNonzeroLabel`)
with no comparable complementary pair. -/
theorem not_octahedral_tucker_of_bound_self (N : ℕ) :
    ∃ lam : {σ : Fin N → SignType // σ ≠ 0} → ℤ,
      (∀ σ, lam (-σ) = -lam σ) ∧ (∀ σ, lam σ ≠ 0) ∧ (∀ σ, (lam σ).natAbs ≤ N) ∧
        ¬ ∃ σ τ : {σ : Fin N → SignType // σ ≠ 0}, SignVec.FaceLE σ.val τ.val ∧ lam σ = -lam τ :=
  ⟨SignVec.firstNonzeroLabel, SignVec.firstNonzeroLabel_neg, SignVec.firstNonzeroLabel_ne_zero,
   SignVec.natAbs_firstNonzeroLabel_le, fun ⟨σ, τ, hface, hcomp⟩ ↦
     SignVec.not_complementary_firstNonzeroLabel σ τ hface hcomp⟩

end OctahedralTucker
