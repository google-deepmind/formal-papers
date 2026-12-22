module

public import PaperLib.GroupTheory.Sofic.Defs
public import PaperLib.Order.Filter.BoundedUltralimit

/-!
# Universal Sofic Ultraproducts and Free-Trace Sofic Representations

This module develops compact-interval real ultralimit calculus over arbitrary index types,
constructs the metric ultraproduct `UniversalSoficGroup ω n` of finite symmetric groups
`Equiv.Perm (Fin (n i))` along an ultrafilter `ω : Ultrafilter ι` with its bi-invariant Hamming
metric, normalized trace, and isometric amplification homomorphisms, and formalizes free-trace
homomorphisms (`UniversalSoficGroup.IsFreeTraceHom`), bundled free-trace sofic representations
(`SoficRep`), their amplification-conjugation quotient space (`SoficRepSpace`), and the
ultraproduct characterization of countable sofic groups.

## Main declarations

- `Ultrafilter.tendsto_limUnder_of_eventually_mem_Icc`,
  `Ultrafilter.limUnder_mem_Icc_of_eventually_mem_Icc`, `Ultrafilter.limUnder_const`,
  `Ultrafilter.limUnder_congr`, `Ultrafilter.limUnder_eq_iff_tendsto`, `Ultrafilter.limUnder_add`,
  `Ultrafilter.limUnder_sub`, `Ultrafilter.limUnder_mul`, `Ultrafilter.limUnder_const_mul`,
  `Ultrafilter.limUnder_le_of_eventually_mem_Icc`, `Ultrafilter.exists_isFree_nat`,
  `Ultrafilter.exists_not_isFree_nat`: compact-interval real ultralimit calculus and free/principal
  ultrafilter witnesses on `ℕ`.
- `PermSeq`, `UniversalSoficGroup`, `UniversalSoficGroup.seqDist`, `UniversalSoficGroup.instGroup`,
  `UniversalSoficGroup.instMetricSpace`, `UniversalSoficGroup.tr`,
  `UniversalSoficGroup.one_sub_tr_inv_mul_eq_dist`, `UniversalSoficGroup.tr_mk_eq_limUnder`,
  `UniversalSoficGroup.amplifyHom`, `UniversalSoficGroup.isometry_amplifyHom`,
  `UniversalSoficGroup.amplifyHom_injective`,
  `UniversalSoficGroup.nontrivial_of_eventually_two_le`: the universal sofic group, its
  diameter-`≤ 1` bi-invariant metric and trace, isometric amplification, and nontriviality.
- `UniversalSoficGroup.IsFreeTraceHom`, `SoficRep`, `SoficRep.amplify`, `SoficRep.conj`,
  `SoficRep.AmplificationStep`, `SoficRep.AmplificationEquiv`, `SoficRepSpace`,
  `SoficRepSpace.mk_eq_of_amplificationEquiv`: free-trace homomorphisms, bundled sofic
  representations, amplification-conjugation steps/equivalence, and quotient space.
- `permTwoDiagHom`, `permTwoSoficRep`, `UniversalSoficGroup.IsFreeTraceHom.isSofic`,
  `SoficRep.isSofic`, `Group.isSofic_of_nonempty_soficRep`, `Group.IsSofic.nonempty_soficRep`,
  `Group.isSofic_iff_nonempty_soficRep`: nontrivial `Equiv.Perm (Fin 2)` witnesses and the
  ultraproduct soficity criterion.
-/

@[expose] public section

namespace Ultrafilter

section IntervalUltralimitCalculus

variable {ι : Type*}

/-- Every real family `f : ι → ℝ` that eventually takes values in a compact interval `Set.Icc a b`
along an ultrafilter `ω` converges along `ω` to `(ω : Filter ι).limUnder f`. -/
theorem tendsto_limUnder_of_eventually_mem_Icc (ω : Ultrafilter ι) {a b : ℝ} {f : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a b) :
    Filter.Tendsto f (ω : Filter ι) (nhds ((ω : Filter ι).limUnder f)) := by
  obtain ⟨x, _, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map f) hf
  exact Filter.Tendsto.limUnder_eq hlim ▸ hlim

/-- If `f : ι → ℝ` eventually lies in `Set.Icc a b` along `ω`, then `(ω : Filter ι).limUnder f`
belongs to `Set.Icc a b`. -/
theorem limUnder_mem_Icc_of_eventually_mem_Icc (ω : Ultrafilter ι) {a b : ℝ} {f : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a b) :
    (ω : Filter ι).limUnder f ∈ Set.Icc a b :=
  isClosed_Icc.mem_of_tendsto (tendsto_limUnder_of_eventually_mem_Icc ω hf) hf

/-- The ultralimit of a constant real family `i ↦ c` along `ω` equals `c`. -/
@[simp]
theorem limUnder_const (ω : Ultrafilter ι) (c : ℝ) : (ω : Filter ι).limUnder (fun _ ↦ c) = c :=
  tendsto_const_nhds.limUnder_eq

/-- Two real families that agree eventually along `ω` have the same ultralimit along `ω`. -/
theorem limUnder_congr (ω : Ultrafilter ι) {f g : ι → ℝ} (h : f =ᶠ[ω] g) :
    (ω : Filter ι).limUnder f = (ω : Filter ι).limUnder g :=
  limUnder_congr_sets h

/-- For `f : ι → ℝ` eventually bounded in `Set.Icc a b` along `ω`, `(ω : Filter ι).limUnder f = c`
holds if and only if `f` tends to `c` along `ω`. -/
theorem limUnder_eq_iff_tendsto (ω : Ultrafilter ι) {a b c : ℝ} {f : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a b) :
    (ω : Filter ι).limUnder f = c ↔ Filter.Tendsto f (ω : Filter ι) (nhds c) :=
  ⟨fun h ↦ h ▸ tendsto_limUnder_of_eventually_mem_Icc ω hf, Filter.Tendsto.limUnder_eq⟩

/-- Additivity of real ultralimits along `ω` on eventually compact-interval-bounded families. -/
theorem limUnder_add (ω : Ultrafilter ι) {a₁ b₁ a₂ b₂ : ℝ} {f g : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a₁ b₁)
    (hg : ∀ᶠ i in (ω : Filter ι), g i ∈ Set.Icc a₂ b₂) :
    (ω : Filter ι).limUnder (fun i ↦ f i + g i) =
      (ω : Filter ι).limUnder f + (ω : Filter ι).limUnder g :=
  ((tendsto_limUnder_of_eventually_mem_Icc ω hf).add
    (tendsto_limUnder_of_eventually_mem_Icc ω hg)).limUnder_eq

/-- Subtraction compatibility of real ultralimits along `ω` on eventually compact-interval-bounded
families. -/
theorem limUnder_sub (ω : Ultrafilter ι) {a₁ b₁ a₂ b₂ : ℝ} {f g : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a₁ b₁)
    (hg : ∀ᶠ i in (ω : Filter ι), g i ∈ Set.Icc a₂ b₂) :
    (ω : Filter ι).limUnder (fun i ↦ f i - g i) =
      (ω : Filter ι).limUnder f - (ω : Filter ι).limUnder g :=
  ((tendsto_limUnder_of_eventually_mem_Icc ω hf).sub
    (tendsto_limUnder_of_eventually_mem_Icc ω hg)).limUnder_eq

/-- Multiplicativity of real ultralimits along `ω` on eventually compact-interval-bounded
families. -/
theorem limUnder_mul (ω : Ultrafilter ι) {a₁ b₁ a₂ b₂ : ℝ} {f g : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a₁ b₁)
    (hg : ∀ᶠ i in (ω : Filter ι), g i ∈ Set.Icc a₂ b₂) :
    (ω : Filter ι).limUnder (fun i ↦ f i * g i) =
      (ω : Filter ι).limUnder f * (ω : Filter ι).limUnder g :=
  ((tendsto_limUnder_of_eventually_mem_Icc ω hf).mul
    (tendsto_limUnder_of_eventually_mem_Icc ω hg)).limUnder_eq

/-- Scalar homogeneity of real ultralimits along `ω` on eventually compact-interval-bounded
families. -/
theorem limUnder_const_mul (ω : Ultrafilter ι) (c : ℝ) {a b : ℝ} {f : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a b) :
    (ω : Filter ι).limUnder (fun i ↦ c * f i) = c * (ω : Filter ι).limUnder f :=
  (tendsto_const_nhds.mul (tendsto_limUnder_of_eventually_mem_Icc ω hf)).limUnder_eq

/-- Eventual monotonicity of real ultralimits along `ω` on eventually compact-interval-bounded
families. -/
theorem limUnder_le_of_eventually_mem_Icc (ω : Ultrafilter ι) {a₁ b₁ a₂ b₂ : ℝ} {f g : ι → ℝ}
    (hf : ∀ᶠ i in (ω : Filter ι), f i ∈ Set.Icc a₁ b₁)
    (hg : ∀ᶠ i in (ω : Filter ι), g i ∈ Set.Icc a₂ b₂)
    (hle : ∀ᶠ i in (ω : Filter ι), f i ≤ g i) :
    (ω : Filter ι).limUnder f ≤ (ω : Filter ι).limUnder g :=
  le_of_tendsto_of_tendsto (tendsto_limUnder_of_eventually_mem_Icc ω hf)
    (tendsto_limUnder_of_eventually_mem_Icc ω hg) hle

/-- Existence of a free ultrafilter on `ℕ`. -/
theorem exists_isFree_nat : ∃ ω : Ultrafilter ℕ, ω.IsFree :=
  ⟨Filter.hyperfilter ℕ, isFree_hyperfilter ℕ⟩

/-- Existence of a non-free (principal) ultrafilter on `ℕ`. -/
theorem exists_not_isFree_nat : ∃ ω : Ultrafilter ℕ, ¬ ω.IsFree := ⟨pure 0, not_isFree_pure 0⟩

end IntervalUltralimitCalculus

end Ultrafilter

/-- The coordinatewise family type `∏ i : ι, Equiv.Perm (Fin (n i))` along `n : ι → ℕ`. -/
abbrev PermSeq {ι : Type*} (n : ι → ℕ) : Type _ := ∀ i : ι, Equiv.Perm (Fin (n i))

namespace UniversalSoficGroup

section SeqDist

variable {ι : Type*}

/-- The ultralimit normalized Hamming pseudometric
$d_H(a, b) = \lim_{i \to \omega} d_H(a_i, b_i)$ on `PermSeq n` along an ultrafilter `ω`. -/
noncomputable def seqDist (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) : ℝ :=
  (ω : Filter ι).limUnder (fun i ↦ (a i).normHammingDist (b i))

/-- Definitional unfolding of `UniversalSoficGroup.seqDist`. -/
theorem seqDist_def (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) :
    seqDist ω a b = (ω : Filter ι).limUnder (fun i ↦ (a i).normHammingDist (b i)) := rfl

private lemma eventually_normHammingDist_mem_Icc (ω : Ultrafilter ι) {n : ι → ℕ}
    (a b : PermSeq n) : ∀ᶠ i in (ω : Filter ι), (a i).normHammingDist (b i) ∈ Set.Icc 0 1 :=
  Filter.Eventually.of_forall fun i ↦ Equiv.Perm.normHammingDist_mem_Icc (a i) (b i)

/-- Coordinatewise normalized Hamming distances converge along `ω` to `seqDist ω a b`. -/
theorem tendsto_seqDist (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) :
    Filter.Tendsto (fun i ↦ (a i).normHammingDist (b i)) (ω : Filter ι) (nhds (seqDist ω a b)) :=
  Ultrafilter.tendsto_limUnder_of_eventually_mem_Icc ω (eventually_normHammingDist_mem_Icc ω a b)

/-- The ultralimit Hamming distance `UniversalSoficGroup.seqDist` lies in `Set.Icc 0 1`. -/
theorem seqDist_mem_Icc (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) :
    seqDist ω a b ∈ Set.Icc 0 1 :=
  Ultrafilter.limUnder_mem_Icc_of_eventually_mem_Icc ω (eventually_normHammingDist_mem_Icc ω a b)

/-- Nonnegativity of `UniversalSoficGroup.seqDist`. -/
theorem seqDist_nonneg (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) : 0 ≤ seqDist ω a b :=
  (seqDist_mem_Icc ω a b).1

/-- Upper bound `seqDist ω a b ≤ 1` for `UniversalSoficGroup.seqDist`. -/
theorem seqDist_le_one (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) : seqDist ω a b ≤ 1 :=
  (seqDist_mem_Icc ω a b).2

/-- Reflexivity `seqDist ω a a = 0` of the ultralimit normalized Hamming pseudometric. -/
@[simp, grind =]
theorem seqDist_self (ω : Ultrafilter ι) {n : ι → ℕ} (a : PermSeq n) : seqDist ω a a = 0 := by
  simp [seqDist_def]

/-- Symmetry of `UniversalSoficGroup.seqDist`. -/
theorem seqDist_comm (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) :
    seqDist ω a b = seqDist ω b a := by simp only [seqDist_def, Equiv.Perm.normHammingDist_comm]

/-- Triangle inequality for `UniversalSoficGroup.seqDist` on `PermSeq n`. -/
theorem seqDist_triangle (ω : Ultrafilter ι) {n : ι → ℕ} (a b c : PermSeq n) :
    seqDist ω a c ≤ seqDist ω a b + seqDist ω b c := by
  rw [seqDist_def, seqDist_def, seqDist_def,
    ← Ultrafilter.limUnder_add ω (eventually_normHammingDist_mem_Icc ω a b)
      (eventually_normHammingDist_mem_Icc ω b c)]
  have hbdd : ∀ᶠ i in (ω : Filter ι),
      (a i).normHammingDist (b i) + (b i).normHammingDist (c i) ∈ Set.Icc (0 : ℝ) (1 + 1) :=
    Filter.Eventually.of_forall fun i ↦
      ⟨add_nonneg (Equiv.Perm.normHammingDist_nonneg _ _) (Equiv.Perm.normHammingDist_nonneg _ _),
        add_le_add (Equiv.Perm.normHammingDist_le_one _ _) (Equiv.Perm.normHammingDist_le_one _ _)⟩
  exact Ultrafilter.limUnder_le_of_eventually_mem_Icc ω
    (eventually_normHammingDist_mem_Icc ω a c) hbdd
    (Filter.Eventually.of_forall fun i ↦ Equiv.Perm.normHammingDist_triangle (a i) (b i) (c i))

/-- Left-translation invariance of `UniversalSoficGroup.seqDist` on `PermSeq n`. -/
@[simp, grind =]
theorem seqDist_mul_left (ω : Ultrafilter ι) {n : ι → ℕ} (c a b : PermSeq n) :
    seqDist ω (c * a) (c * b) = seqDist ω a b := by simp [seqDist_def]

/-- Right-translation invariance of `UniversalSoficGroup.seqDist` on `PermSeq n`. -/
@[simp, grind =]
theorem seqDist_mul_right (ω : Ultrafilter ι) {n : ι → ℕ} (a b c : PermSeq n) :
    seqDist ω (a * c) (b * c) = seqDist ω a b := by simp [seqDist_def]

/-- Inversion invariance of `UniversalSoficGroup.seqDist` on `PermSeq n`. -/
@[simp, grind =]
theorem seqDist_inv (ω : Ultrafilter ι) {n : ι → ℕ} (a b : PermSeq n) :
    seqDist ω a⁻¹ b⁻¹ = seqDist ω a b := by simp [seqDist_def]

/-- Product subadditivity $d_H(a_1 a_2, b_1 b_2) \le d_H(a_1, b_1) + d_H(a_2, b_2)$ on
`PermSeq n`. -/
theorem seqDist_mul_le_add (ω : Ultrafilter ι) {n : ι → ℕ} (a₁ a₂ b₁ b₂ : PermSeq n) :
    seqDist ω (a₁ * a₂) (b₁ * b₂) ≤ seqDist ω a₁ b₁ + seqDist ω a₂ b₂ := by
  calc
    seqDist ω (a₁ * a₂) (b₁ * b₂) ≤
        seqDist ω (a₁ * a₂) (a₁ * b₂) + seqDist ω (a₁ * b₂) (b₁ * b₂) := seqDist_triangle ω _ _ _
    _ = seqDist ω a₂ b₂ + seqDist ω a₁ b₁ := by rw [seqDist_mul_left, seqDist_mul_right]
    _ = seqDist ω a₁ b₁ + seqDist ω a₂ b₂ := add_comm _ _

/-- Metric congruence on `PermSeq n` identifying families at ultralimit Hamming distance `0`. -/
abbrev setoid (ω : Ultrafilter ι) (n : ι → ℕ) : Setoid (PermSeq n) where
  r a b := seqDist ω a b = 0
  iseqv :=
    { refl := seqDist_self ω
      symm := fun h ↦ by rwa [seqDist_comm]
      trans := fun {a b c} h₁ h₂ ↦ le_antisymm
        ((seqDist_triangle ω a b c).trans (by linarith)) (seqDist_nonneg ω a c) }

end SeqDist

end UniversalSoficGroup

/-- The *universal sofic group* $\mathcal{U}_\omega(n) = \prod_{i \to \omega}
\mathrm{Perm}(\mathrm{Fin}(n_i))$, defined as the metric ultraproduct of `Equiv.Perm (Fin (n i))`
along an ultrafilter `ω : Ultrafilter ι`. -/
def UniversalSoficGroup {ι : Type*} (ω : Ultrafilter ι) (n : ι → ℕ) : Type _ :=
  Quotient (UniversalSoficGroup.setoid ω n)

namespace UniversalSoficGroup

section GroupMetricAndTrace

variable {ι : Type*} {ω : Ultrafilter ι} {n : ι → ℕ}

/-- Quotient projection `PermSeq n → UniversalSoficGroup ω n`. -/
def mk (a : PermSeq n) : UniversalSoficGroup ω n := Quotient.mk (setoid ω n) a

/-- Definitional unfolding of `UniversalSoficGroup.mk`. -/
theorem mk_def (a : PermSeq n) :
    (mk a : UniversalSoficGroup ω n) = Quotient.mk (setoid ω n) a := rfl

/-- Equality criterion in `UniversalSoficGroup ω n` via vanishing ultralimit Hamming distance. -/
@[simp, grind =]
theorem mk_eq_iff {a b : PermSeq n} :
    (mk a : UniversalSoficGroup ω n) = mk b ↔ seqDist ω a b = 0 := Quotient.eq

/-- Quotient induction principle for `UniversalSoficGroup`. -/
@[elab_as_elim]
theorem ind {motive : UniversalSoficGroup ω n → Prop}
    (h : ∀ a : PermSeq n, motive (mk a)) (x : UniversalSoficGroup ω n) : motive x :=
  Quotient.ind h x

/-- Two-variable quotient induction principle for `UniversalSoficGroup`. -/
@[elab_as_elim]
theorem ind₂ {motive : UniversalSoficGroup ω n → UniversalSoficGroup ω n → Prop}
    (h : ∀ a b : PermSeq n, motive (mk a) (mk b)) (x y : UniversalSoficGroup ω n) : motive x y :=
  Quotient.ind₂ h x y

/-- Three-variable quotient induction principle for `UniversalSoficGroup`. -/
@[elab_as_elim]
theorem ind₃
    {motive : UniversalSoficGroup ω n → UniversalSoficGroup ω n → UniversalSoficGroup ω n → Prop}
    (h : ∀ a b c : PermSeq n, motive (mk a) (mk b) (mk c))
    (x y z : UniversalSoficGroup ω n) : motive x y z := by
  induction x using ind; induction y using ind; induction z using ind; exact h _ _ _

/-- Group structure on `UniversalSoficGroup ω n` induced by coordinatewise multiplication. -/
noncomputable instance instGroup : Group (UniversalSoficGroup ω n) where
  one := mk 1
  mul := Quotient.lift₂ (fun a b ↦ mk (a * b)) fun a₁ a₂ b₁ b₂ h₁ h₂ ↦
    mk_eq_iff.mpr <| le_antisymm ((seqDist_mul_le_add ω a₁ a₂ b₁ b₂).trans (by
      have h1 : seqDist ω a₁ b₁ = 0 := h₁; have h2 : seqDist ω a₂ b₂ = 0 := h₂; linarith))
      (seqDist_nonneg ω _ _)
  inv := Quotient.lift (fun a ↦ mk a⁻¹) fun a b h ↦ by
    have h' : seqDist ω a b = 0 := h
    exact mk_eq_iff.mpr (by simpa [seqDist_inv] using h')
  mul_assoc x y z := by induction x, y, z using ind₃; exact congr_arg mk (mul_assoc _ _ _)
  one_mul x := by induction x using ind; exact congr_arg mk (one_mul _)
  mul_one x := by induction x using ind; exact congr_arg mk (mul_one _)
  inv_mul_cancel x := by induction x using ind; exact congr_arg mk (inv_mul_cancel _)

/-- The quotient projection `UniversalSoficGroup.mk` preserves the identity element. -/
@[simp, grind =]
theorem mk_one : (mk 1 : UniversalSoficGroup ω n) = 1 := rfl

/-- The quotient projection `UniversalSoficGroup.mk` preserves multiplication. -/
@[simp, grind =]
theorem mk_mul (a b : PermSeq n) : (mk (a * b) : UniversalSoficGroup ω n) = mk a * mk b := rfl

/-- The quotient projection `UniversalSoficGroup.mk` preserves inversion. -/
@[simp, grind =]
theorem mk_inv (a : PermSeq n) : (mk a⁻¹ : UniversalSoficGroup ω n) = (mk a)⁻¹ := rfl

/-- Bi-invariant Hamming metric on `UniversalSoficGroup ω n`. -/
noncomputable instance instMetricSpace : MetricSpace (UniversalSoficGroup ω n) where
  dist := Quotient.lift₂ (seqDist ω) fun a₁ b₁ a₂ b₂ h₁ h₂ ↦ by
    have h1 : seqDist ω a₁ a₂ = 0 := h₁; have h2 : seqDist ω b₁ b₂ = 0 := h₂
    have ht1 := seqDist_triangle ω a₁ a₂ b₁; have ht2 := seqDist_triangle ω a₂ b₂ b₁
    have ht3 := seqDist_triangle ω a₂ a₁ b₂; have ht4 := seqDist_triangle ω a₁ b₁ b₂
    have hc1 := seqDist_comm ω b₂ b₁; have hc2 := seqDist_comm ω a₂ a₁; linarith
  dist_self x := by induction x using ind; exact seqDist_self ω _
  dist_comm x y := by induction x, y using ind₂; exact seqDist_comm ω _ _
  dist_triangle x y z := by induction x, y, z using ind₃; exact seqDist_triangle ω _ _ _
  eq_of_dist_eq_zero {x y} := by induction x, y using ind₂; exact mk_eq_iff.mpr

/-- Evaluation of the Hamming metric on quotient representatives `mk a` and `mk b`. -/
@[simp, grind =]
theorem dist_mk (a b : PermSeq n) :
    dist (mk a : UniversalSoficGroup ω n) (mk b) = seqDist ω a b := rfl

/-- The Hamming metric on `UniversalSoficGroup ω n` has diameter at most `1`. -/
theorem dist_le_one (x y : UniversalSoficGroup ω n) : dist x y ≤ 1 := by
  induction x, y using ind₂; exact seqDist_le_one ω _ _

/-- Left-translation invariance of `dist` on `UniversalSoficGroup ω n`. -/
@[simp, grind =]
theorem dist_mul_left (z x y : UniversalSoficGroup ω n) : dist (z * x) (z * y) = dist x y := by
  induction z, x, y using ind₃; rw [← mk_mul, ← mk_mul, dist_mk, dist_mk, seqDist_mul_left]

/-- Right-translation invariance of `dist` on `UniversalSoficGroup ω n`. -/
@[simp, grind =]
theorem dist_mul_right (x y z : UniversalSoficGroup ω n) : dist (x * z) (y * z) = dist x y := by
  induction x, y, z using ind₃; rw [← mk_mul, ← mk_mul, dist_mk, dist_mk, seqDist_mul_right]

/-- Inversion invariance of `dist` on `UniversalSoficGroup ω n`. -/
@[simp, grind =]
theorem dist_inv (x y : UniversalSoficGroup ω n) : dist x⁻¹ y⁻¹ = dist x y := by
  induction x, y using ind₂; rw [← mk_inv, ← mk_inv, dist_mk, dist_mk, seqDist_inv]

/-- Conjugation invariance of `dist` on `UniversalSoficGroup ω n`. -/
theorem dist_conj (z x y : UniversalSoficGroup ω n) :
    dist (z * x * z⁻¹) (z * y * z⁻¹) = dist x y := by rw [dist_mul_right, dist_mul_left]

/-- Product subadditivity $d_H(x_1 x_2, y_1 y_2) \le d_H(x_1, y_1) + d_H(x_2, y_2)$ on
`UniversalSoficGroup ω n`. -/
theorem dist_mul_le_add (x₁ x₂ y₁ y₂ : UniversalSoficGroup ω n) :
    dist (x₁ * x₂) (y₁ * y₂) ≤ dist x₁ y₁ + dist x₂ y₂ := by
  induction x₁, x₂ using ind₂; induction y₁, y₂ using ind₂
  rw [← mk_mul, ← mk_mul, dist_mk, dist_mk, dist_mk]
  exact seqDist_mul_le_add ω _ _ _ _

/-- The normalized trace $\mathrm{Tr}(p) = 1 - d_H(p, 1)$ on `UniversalSoficGroup ω n`. -/
noncomputable def tr (p : UniversalSoficGroup ω n) : ℝ := 1 - dist p 1

/-- Definitional unfolding of `UniversalSoficGroup.tr`. -/
theorem tr_def (p : UniversalSoficGroup ω n) : p.tr = 1 - dist p 1 := rfl

/-- The normalized trace of `1` in `UniversalSoficGroup ω n` equals `1`. -/
@[simp, grind =]
theorem tr_one : (1 : UniversalSoficGroup ω n).tr = 1 := by simp [tr_def]

/-- Nonnegativity of `UniversalSoficGroup.tr`. -/
theorem tr_nonneg (p : UniversalSoficGroup ω n) : 0 ≤ p.tr := sub_nonneg.mpr (dist_le_one p 1)

/-- Upper bound `p.tr ≤ 1` for `UniversalSoficGroup.tr`. -/
theorem tr_le_one (p : UniversalSoficGroup ω n) : p.tr ≤ 1 := sub_le_self 1 dist_nonneg

/-- For every `p : UniversalSoficGroup ω n`, `p.tr` lies in `Set.Icc 0 1`. -/
theorem tr_mem_Icc (p : UniversalSoficGroup ω n) : p.tr ∈ Set.Icc 0 1 := ⟨tr_nonneg p, tr_le_one p⟩

/-- Inversion invariance of `UniversalSoficGroup.tr`. -/
@[simp, grind =]
theorem tr_inv (p : UniversalSoficGroup ω n) : p⁻¹.tr = p.tr := by
  have h : dist p⁻¹ (1 : UniversalSoficGroup ω n)⁻¹ = dist p 1 := dist_inv p 1
  rw [inv_one] at h; rw [tr_def, tr_def, h]

/-- Conjugation invariance $\mathrm{Tr}(q p q^{-1}) = \mathrm{Tr}(p)$ on
`UniversalSoficGroup ω n`. -/
@[simp, grind =]
theorem tr_conj (q p : UniversalSoficGroup ω n) : (q * p * q⁻¹).tr = p.tr := by
  have h : dist (q * p * q⁻¹) (q * 1 * q⁻¹) = dist p 1 := dist_conj q p 1
  rw [mul_one, mul_inv_cancel] at h; rw [tr_def, tr_def, h]

/-- Identity $1 - \mathrm{Tr}(p^{-1} q) = d_H(p, q)$ on `UniversalSoficGroup ω n`. -/
theorem one_sub_tr_inv_mul_eq_dist (p q : UniversalSoficGroup ω n) :
    1 - (p⁻¹ * q).tr = dist p q := by
  rw [tr_def, sub_sub_cancel, ← dist_mul_left p, mul_inv_cancel_left, mul_one, dist_comm]

/-- For every `a : PermSeq n`, `(mk a).tr` equals the ultralimit of `(a i).permTrace`. -/
theorem tr_mk_eq_limUnder (a : PermSeq n) :
    (mk a : UniversalSoficGroup ω n).tr = (ω : Filter ι).limUnder (fun i ↦ (a i).permTrace) := by
  have hfn : (fun i ↦ 1 - (a i).normHammingDist ((1 : PermSeq n) i)) =
      fun i ↦ (a i).permTrace := funext fun i ↦ (Equiv.Perm.permTrace_def (a i)).symm
  rw [tr_def, ← mk_one, dist_mk, seqDist_def, ← Ultrafilter.limUnder_const ω 1,
    ← Ultrafilter.limUnder_sub ω (Filter.Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩)
      (eventually_normHammingDist_mem_Icc ω a 1), hfn]

/-- Tensor amplification
$[a]_\omega \mapsto [(a_i \otimes \mathrm{id}_{[r_i]})_{i \in \iota}]_\omega$ along positive
multiplicities `r : ι → ℕ` bundled as a group homomorphism. -/
noncomputable def amplifyHom (r : ι → ℕ) (hr : ∀ i, 0 < r i) :
    UniversalSoficGroup ω n →* UniversalSoficGroup ω (fun i ↦ n i * r i) where
  toFun := Quotient.lift (fun a ↦ mk (fun i ↦ (a i).finAmplify (r i))) fun a b h ↦ by
    have h' : seqDist ω a b = 0 := h
    exact mk_eq_iff.mpr (by simpa only [seqDist_def,
      Equiv.Perm.normHammingDist_finAmplify (hr _)] using h')
  map_one' := congr_arg mk (funext fun i ↦ Equiv.Perm.finAmplify_one (r i))
  map_mul' x y := by
    induction x, y using ind₂
    exact congr_arg mk (funext fun i ↦ Equiv.Perm.finAmplify_mul (r i) _ _)

/-- Definitional unfolding of the underlying function of `UniversalSoficGroup.amplifyHom`. -/
theorem amplifyHom_def (r : ι → ℕ) (hr : ∀ i, 0 < r i) :
    ⇑(amplifyHom (ω := ω) (n := n) r hr) =
      Quotient.lift (fun a ↦ mk (fun i ↦ (a i).finAmplify (r i))) fun a b h ↦ by
        have h' : seqDist ω a b = 0 := h
        exact mk_eq_iff.mpr (by simpa only [seqDist_def,
          Equiv.Perm.normHammingDist_finAmplify (hr _)] using h') := rfl

/-- Evaluation of `UniversalSoficGroup.amplifyHom` on a quotient representative `mk a`. -/
@[simp, grind =]
theorem amplifyHom_mk (r : ι → ℕ) (hr : ∀ i, 0 < r i) (a : PermSeq n) :
    amplifyHom r hr (mk a : UniversalSoficGroup ω n) = mk (fun i ↦ (a i).finAmplify (r i)) := rfl

/-- Tensor amplification along positive multiplicities preserves `dist` on
`UniversalSoficGroup ω n`. -/
@[simp, grind =]
theorem dist_amplifyHom (r : ι → ℕ) (hr : ∀ i, 0 < r i) (x y : UniversalSoficGroup ω n) :
    dist (amplifyHom r hr x) (amplifyHom r hr y) = dist x y := by
  induction x, y using ind₂
  simp only [amplifyHom_mk, dist_mk, seqDist_def, Equiv.Perm.normHammingDist_finAmplify (hr _)]

/-- Tensor amplification `UniversalSoficGroup.amplifyHom` is an isometry. -/
theorem isometry_amplifyHom (r : ι → ℕ) (hr : ∀ i, 0 < r i) :
    Isometry (amplifyHom (ω := ω) (n := n) r hr) :=
  Isometry.of_dist_eq (dist_amplifyHom r hr)

/-- Tensor amplification `UniversalSoficGroup.amplifyHom` is injective. -/
theorem amplifyHom_injective (r : ι → ℕ) (hr : ∀ i, 0 < r i) :
    Function.Injective (amplifyHom (ω := ω) (n := n) r hr) :=
  (isometry_amplifyHom r hr).injective

/-- Tensor amplification along positive multiplicities preserves `UniversalSoficGroup.tr`. -/
@[simp, grind =]
theorem tr_amplifyHom (r : ι → ℕ) (hr : ∀ i, 0 < r i) (x : UniversalSoficGroup ω n) :
    (amplifyHom r hr x).tr = x.tr := by
  rw [tr_def, tr_def, ← map_one (amplifyHom r hr), dist_amplifyHom]

/-- Whenever `2 ≤ n i` eventually along `ω`, `UniversalSoficGroup ω n` is nontrivial. -/
theorem nontrivial_of_eventually_two_le (hn : ∀ᶠ i in (ω : Filter ι), 2 ≤ n i) :
    Nontrivial (UniversalSoficGroup ω n) := by
  refine ⟨⟨1, mk (fun i ↦ finRotate (n i)), fun h ↦ ?_⟩⟩
  have hd0 : seqDist ω 1 (fun i ↦ finRotate (n i)) = 0 := mk_eq_iff.mp (mk_one.symm ▸ h)
  have heq : (fun i ↦ ((1 : PermSeq n) i).normHammingDist (finRotate (n i))) =ᶠ[ω]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [hn] with i hi; exact Equiv.Perm.normHammingDist_one_finRotate hi
  have hd1 : seqDist ω 1 (fun i ↦ finRotate (n i)) = 1 := by
    rw [seqDist_def, Ultrafilter.limUnder_congr ω heq, Ultrafilter.limUnder_const]
  linarith

end GroupMetricAndTrace

section FreeTraceHom

variable {G : Type*} [Group G] {ι : Type*} {ω : Ultrafilter ι} {n : ι → ℕ}

/-- A group homomorphism `φ : G →* UniversalSoficGroup ω n` is a *free-trace homomorphism* if
`(φ g).tr = 0` for every non-identity element `g ≠ 1` in `G`. -/
def IsFreeTraceHom (φ : G →* UniversalSoficGroup ω n) : Prop := ∀ g : G, g ≠ 1 → (φ g).tr = 0

/-- Definitional unfolding of `UniversalSoficGroup.IsFreeTraceHom`. -/
theorem isFreeTraceHom_def (φ : G →* UniversalSoficGroup ω n) :
    IsFreeTraceHom φ = (∀ g : G, g ≠ 1 → (φ g).tr = 0) := rfl

/-- Characterization of `UniversalSoficGroup.IsFreeTraceHom` as vanishing trace on `g ≠ 1`. -/
@[simp, grind =]
theorem isFreeTraceHom_iff (φ : G →* UniversalSoficGroup ω n) :
    IsFreeTraceHom φ ↔ ∀ g : G, g ≠ 1 → (φ g).tr = 0 := Iff.rfl

/-- Under `UniversalSoficGroup.IsFreeTraceHom φ`, every `g ≠ 1` has `(φ g).tr = 0`. -/
theorem IsFreeTraceHom.tr_eq_zero_of_ne_one {φ : G →* UniversalSoficGroup ω n}
    (hφ : IsFreeTraceHom φ) {g : G} (hg : g ≠ 1) : (φ g).tr = 0 := hφ g hg

/-- Postcomposing a free-trace homomorphism with `amplifyHom` yields a free-trace homomorphism. -/
theorem IsFreeTraceHom.amplify {φ : G →* UniversalSoficGroup ω n} (hφ : IsFreeTraceHom φ)
    (r : ι → ℕ) (hr : ∀ i, 0 < r i) : IsFreeTraceHom ((amplifyHom r hr).comp φ) :=
  fun g hg ↦ (tr_amplifyHom r hr (φ g)).trans (hφ.tr_eq_zero_of_ne_one hg)

/-- Conjugating a free-trace homomorphism by `u` yields a free-trace homomorphism. -/
theorem IsFreeTraceHom.conj {φ : G →* UniversalSoficGroup ω n} (hφ : IsFreeTraceHom φ)
    (u : UniversalSoficGroup ω n) : IsFreeTraceHom ((MulAut.conj u).toMonoidHom.comp φ) :=
  fun g hg ↦ (tr_conj u (φ g)).trans (hφ.tr_eq_zero_of_ne_one hg)

end FreeTraceHom

end UniversalSoficGroup

/-- A bundled free-trace sofic representation of a group `G` along an ultrafilter `ω`. -/
structure SoficRep (G : Type*) [Group G] {ι : Type*} (ω : Ultrafilter ι) where
  /-- Coordinate degree family `i ↦ deg i`. -/
  deg : ι → ℕ
  /-- Strict positivity of every coordinate degree. -/
  deg_pos : ∀ i, 0 < deg i
  /-- Underlying group homomorphism into the universal sofic group. -/
  toHom : G →* UniversalSoficGroup ω deg
  /-- Free-trace property on non-identity group elements. -/
  isFreeTraceHom_toHom : UniversalSoficGroup.IsFreeTraceHom toHom

namespace SoficRep

section OperationsAndRelations

variable {G : Type*} [Group G] {ι : Type*} {ω : Ultrafilter ι}

/-- Character trace $\mathrm{Tr}_\Theta(g) = \mathrm{Tr}(\Theta(g))$ of `Θ : SoficRep G ω`. -/
noncomputable def tr (Θ : SoficRep G ω) (g : G) : ℝ := (Θ.toHom g).tr

/-- Definitional unfolding of `SoficRep.tr`. -/
theorem tr_def (Θ : SoficRep G ω) (g : G) : Θ.tr g = (Θ.toHom g).tr := rfl

/-- Under any `Θ : SoficRep G ω`, the identity element has trace `1`. -/
@[simp, grind =]
theorem tr_one (Θ : SoficRep G ω) : Θ.tr 1 = 1 := by simp [tr_def]

/-- Under any `Θ : SoficRep G ω`, every non-identity element `g ≠ 1` has trace `0`. -/
theorem tr_eq_zero_of_ne_one (Θ : SoficRep G ω) {g : G} (hg : g ≠ 1) : Θ.tr g = 0 :=
  Θ.isFreeTraceHom_toHom.tr_eq_zero_of_ne_one hg

/-- Nonnegativity of `SoficRep.tr`. -/
theorem tr_nonneg (Θ : SoficRep G ω) (g : G) : 0 ≤ Θ.tr g :=
  UniversalSoficGroup.tr_nonneg (Θ.toHom g)

/-- Upper bound `Θ.tr g ≤ 1` for `SoficRep.tr`. -/
theorem tr_le_one (Θ : SoficRep G ω) (g : G) : Θ.tr g ≤ 1 :=
  UniversalSoficGroup.tr_le_one (Θ.toHom g)

/-- Inversion invariance of `SoficRep.tr` on `G`. -/
@[simp, grind =]
theorem tr_inv (Θ : SoficRep G ω) (g : G) : Θ.tr g⁻¹ = Θ.tr g := by simp [tr_def]

/-- Conjugation invariance of `SoficRep.tr` on `G`. -/
@[simp, grind =]
theorem tr_conj_elem (Θ : SoficRep G ω) (h g : G) : Θ.tr (h * g * h⁻¹) = Θ.tr g := by simp [tr_def]

/-- Tensor amplification $\Theta \otimes \mathrm{id}_r$ of `Θ : SoficRep G ω` along `r : ι → ℕ`. -/
noncomputable def amplify (Θ : SoficRep G ω) (r : ι → ℕ) (hr : ∀ i, 0 < r i) : SoficRep G ω where
  deg i := Θ.deg i * r i
  deg_pos i := Nat.mul_pos (Θ.deg_pos i) (hr i)
  toHom := (UniversalSoficGroup.amplifyHom r hr).comp Θ.toHom
  isFreeTraceHom_toHom := Θ.isFreeTraceHom_toHom.amplify r hr

/-- Definitional unfolding of `SoficRep.amplify`. -/
theorem amplify_def (Θ : SoficRep G ω) (r : ι → ℕ) (hr : ∀ i, 0 < r i) :
    Θ.amplify r hr = ⟨fun i ↦ Θ.deg i * r i, fun i ↦ Nat.mul_pos (Θ.deg_pos i) (hr i),
      (UniversalSoficGroup.amplifyHom r hr).comp Θ.toHom,
      Θ.isFreeTraceHom_toHom.amplify r hr⟩ := rfl

/-- Coordinate degrees of `SoficRep.amplify` scale pointwise by `r`. -/
@[simp, grind =]
theorem amplify_deg (Θ : SoficRep G ω) (r : ι → ℕ) (hr : ∀ i, 0 < r i) (i : ι) :
    (Θ.amplify r hr).deg i = Θ.deg i * r i := rfl

/-- Underlying homomorphism of `SoficRep.amplify`. -/
@[simp, grind =]
theorem amplify_toHom (Θ : SoficRep G ω) (r : ι → ℕ) (hr : ∀ i, 0 < r i) :
    (Θ.amplify r hr).toHom = (UniversalSoficGroup.amplifyHom r hr).comp Θ.toHom := rfl

/-- Tensor amplification preserves `SoficRep.tr`. -/
@[simp, grind =]
theorem tr_amplify (Θ : SoficRep G ω) (r : ι → ℕ) (hr : ∀ i, 0 < r i) (g : G) :
    (Θ.amplify r hr).tr g = Θ.tr g :=
  UniversalSoficGroup.tr_amplifyHom r hr (Θ.toHom g)

/-- Conjugation $g \mapsto u \Phi(g) u^{-1}$ of a group homomorphism `Φ : G →* H` by `u : H`. -/
def conjHom {H : Type*} [Group H] (u : H) (Φ : G →* H) : G →* H :=
  (MulAut.conj u).toMonoidHom.comp Φ

/-- Definitional unfolding of `SoficRep.conjHom`. -/
theorem conjHom_def {H : Type*} [Group H] (u : H) (Φ : G →* H) :
    conjHom u Φ = (MulAut.conj u).toMonoidHom.comp Φ := rfl

/-- Evaluation of `SoficRep.conjHom` at `g : G`. -/
@[simp, grind =]
theorem conjHom_apply {H : Type*} [Group H] (u : H) (Φ : G →* H) (g : G) :
    conjHom u Φ g = u * Φ g * u⁻¹ := rfl

/-- Unitary conjugate $\Theta^u$ of `Θ : SoficRep G ω` by `u : UniversalSoficGroup ω Θ.deg`. -/
noncomputable def conj (Θ : SoficRep G ω) (u : UniversalSoficGroup ω Θ.deg) : SoficRep G ω where
  deg := Θ.deg
  deg_pos := Θ.deg_pos
  toHom := conjHom u Θ.toHom
  isFreeTraceHom_toHom := Θ.isFreeTraceHom_toHom.conj u

/-- Definitional unfolding of `SoficRep.conj`. -/
theorem conj_def (Θ : SoficRep G ω) (u : UniversalSoficGroup ω Θ.deg) :
    Θ.conj u = ⟨Θ.deg, Θ.deg_pos, conjHom u Θ.toHom, Θ.isFreeTraceHom_toHom.conj u⟩ := rfl

/-- Unitary conjugation leaves the coordinate degrees of `Θ : SoficRep G ω` unchanged. -/
@[simp, grind =]
theorem conj_deg (Θ : SoficRep G ω) (u : UniversalSoficGroup ω Θ.deg) (i : ι) :
    (Θ.conj u).deg i = Θ.deg i := rfl

/-- Underlying homomorphism of `SoficRep.conj`. -/
@[simp, grind =]
theorem conj_toHom (Θ : SoficRep G ω) (u : UniversalSoficGroup ω Θ.deg) :
    (Θ.conj u).toHom = conjHom u Θ.toHom := rfl

/-- Unitary conjugation preserves `SoficRep.tr`. -/
@[simp, grind =]
theorem tr_conj (Θ : SoficRep G ω) (u : UniversalSoficGroup ω Θ.deg) (g : G) :
    (Θ.conj u).tr g = Θ.tr g :=
  UniversalSoficGroup.tr_conj u (Θ.toHom g)

/-- Conjugating `Θ : SoficRep G ω` by `1` returns `Θ`. -/
@[simp, grind =]
theorem conj_one (Θ : SoficRep G ω) : Θ.conj 1 = Θ := by
  rcases Θ with ⟨deg, deg_pos, toHom, hfree⟩
  have hhom : conjHom (1 : UniversalSoficGroup ω deg) toHom = toHom := by
    ext g; simp [conjHom_apply]
  simp only [conj_def, hhom]

/-- Directed amplification-conjugation step `Θ₁ →_ac Θ₂` on `SoficRep G ω`. -/
def AmplificationStep (Θ₁ Θ₂ : SoficRep G ω) : Prop :=
  (∃ (r : ι → ℕ) (hr : ∀ i, 0 < r i), Θ₂ = Θ₁.amplify r hr) ∨
    ∃ u : UniversalSoficGroup ω Θ₁.deg, Θ₂ = Θ₁.conj u

/-- Definitional unfolding of `SoficRep.AmplificationStep`. -/
theorem amplificationStep_def (Θ₁ Θ₂ : SoficRep G ω) :
    AmplificationStep Θ₁ Θ₂ =
      ((∃ (r : ι → ℕ) (hr : ∀ i, 0 < r i), Θ₂ = Θ₁.amplify r hr) ∨
        ∃ u : UniversalSoficGroup ω Θ₁.deg, Θ₂ = Θ₁.conj u) := rfl

/-- Characterization of `SoficRep.AmplificationStep` as either amplification or conjugation. -/
@[simp, grind =]
theorem amplificationStep_iff (Θ₁ Θ₂ : SoficRep G ω) :
    AmplificationStep Θ₁ Θ₂ ↔
      (∃ (r : ι → ℕ) (hr : ∀ i, 0 < r i), Θ₂ = Θ₁.amplify r hr) ∨
        ∃ u : UniversalSoficGroup ω Θ₁.deg, Θ₂ = Θ₁.conj u := Iff.rfl

/-- Cross-dimension amplification equivalence between `Θ₁, Θ₂ : SoficRep G ω`. -/
def AmplificationEquiv (Θ₁ Θ₂ : SoficRep G ω) : Prop :=
  ∃ (r s : ι → ℕ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
    (u : UniversalSoficGroup ω (fun i ↦ Θ₁.deg i * r i)),
    (Θ₁.amplify r hr).conj u = Θ₂.amplify s hs

/-- Definitional unfolding of `SoficRep.AmplificationEquiv`. -/
theorem amplificationEquiv_def (Θ₁ Θ₂ : SoficRep G ω) :
    AmplificationEquiv Θ₁ Θ₂ =
      (∃ (r s : ι → ℕ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
        (u : UniversalSoficGroup ω (fun i ↦ Θ₁.deg i * r i)),
        (Θ₁.amplify r hr).conj u = Θ₂.amplify s hs) := rfl

/-- Characterization of `SoficRep.AmplificationEquiv` via common amplification and conjugation. -/
@[simp, grind =]
theorem amplificationEquiv_iff (Θ₁ Θ₂ : SoficRep G ω) :
    AmplificationEquiv Θ₁ Θ₂ ↔
      ∃ (r s : ι → ℕ) (hr : ∀ i, 0 < r i) (hs : ∀ i, 0 < s i)
        (u : UniversalSoficGroup ω (fun i ↦ Θ₁.deg i * r i)),
        (Θ₁.amplify r hr).conj u = Θ₂.amplify s hs := Iff.rfl

/-- Reflexivity of `SoficRep.AmplificationEquiv`. -/
theorem amplificationEquiv_refl (Θ : SoficRep G ω) : AmplificationEquiv Θ Θ :=
  ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ Nat.one_pos, fun _ ↦ Nat.one_pos, 1,
    conj_one (Θ.amplify (fun _ ↦ 1) (fun _ ↦ Nat.one_pos))⟩

end OperationsAndRelations

end SoficRep

/-- Quotient space $\mathcal{R}_{\mathrm{sof}}(G, \omega)$ of `SoficRep G ω` modulo
`SoficRep.AmplificationStep`. -/
def SoficRepSpace (G : Type*) [Group G] {ι : Type*} (ω : Ultrafilter ι) : Type _ :=
  Quot (SoficRep.AmplificationStep (G := G) (ω := ω))

namespace SoficRepSpace

section QuotientSpace

variable {G : Type*} [Group G] {ι : Type*} {ω : Ultrafilter ι}

/-- Quotient projection `SoficRep G ω → SoficRepSpace G ω`. -/
def mk (Θ : SoficRep G ω) : SoficRepSpace G ω := Quot.mk SoficRep.AmplificationStep Θ

/-- Definitional unfolding of `SoficRepSpace.mk`. -/
theorem mk_def (Θ : SoficRep G ω) : mk Θ = Quot.mk SoficRep.AmplificationStep Θ := rfl

/-- Quotient induction principle for `SoficRepSpace`. -/
@[elab_as_elim]
theorem ind {motive : SoficRepSpace G ω → Prop} (h : ∀ Θ : SoficRep G ω, motive (mk Θ))
    (x : SoficRepSpace G ω) : motive x := Quot.ind h x

/-- Character trace on `SoficRepSpace G ω` descended from `SoficRep.tr`. -/
noncomputable def tr (x : SoficRepSpace G ω) (g : G) : ℝ :=
  Quot.liftOn x (fun Θ ↦ Θ.tr g) fun _ _ h ↦ by rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- Definitional unfolding of `SoficRepSpace.tr`. -/
theorem tr_def (x : SoficRepSpace G ω) (g : G) :
    x.tr g = Quot.liftOn x (fun Θ ↦ Θ.tr g) (fun _ _ h ↦ by
      rcases h with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> simp) := rfl

/-- Evaluation of `SoficRepSpace.tr` on a quotient representative `mk Θ`. -/
@[simp, grind =]
theorem tr_mk (Θ : SoficRep G ω) (g : G) : (mk Θ).tr g = Θ.tr g := rfl

/-- On every equivalence class in `SoficRepSpace G ω`, the identity element has trace `1`. -/
@[simp, grind =]
theorem tr_one (x : SoficRepSpace G ω) : x.tr 1 = 1 := ind (fun Θ ↦ Θ.tr_one) x

/-- On every equivalence class in `SoficRepSpace G ω`, every `g ≠ 1` has trace `0`. -/
theorem tr_eq_zero_of_ne_one (x : SoficRepSpace G ω) {g : G} (hg : g ≠ 1) : x.tr g = 0 :=
  ind (fun Θ ↦ Θ.tr_eq_zero_of_ne_one hg) x

/-- Nonnegativity of `SoficRepSpace.tr`. -/
theorem tr_nonneg (x : SoficRepSpace G ω) (g : G) : 0 ≤ x.tr g := ind (fun Θ ↦ Θ.tr_nonneg g) x

/-- Upper bound `x.tr g ≤ 1` for `SoficRepSpace.tr`. -/
theorem tr_le_one (x : SoficRepSpace G ω) (g : G) : x.tr g ≤ 1 := ind (fun Θ ↦ Θ.tr_le_one g) x

/-- Tensor amplification preserves equivalence classes in `SoficRepSpace G ω`. -/
@[simp, grind =]
theorem mk_amplify (Θ : SoficRep G ω) (r : ι → ℕ) (hr : ∀ i, 0 < r i) :
    mk (Θ.amplify r hr) = mk Θ := by
  have hrel : SoficRep.AmplificationStep Θ (Θ.amplify r hr) := Or.inl ⟨r, hr, rfl⟩
  exact (Quot.sound hrel).symm

/-- Unitary conjugation preserves equivalence classes in `SoficRepSpace G ω`. -/
@[simp, grind =]
theorem mk_conj (Θ : SoficRep G ω) (u : UniversalSoficGroup ω Θ.deg) :
    mk (Θ.conj u) = mk Θ := by
  have hrel : SoficRep.AmplificationStep Θ (Θ.conj u) := Or.inr ⟨u, rfl⟩
  exact (Quot.sound hrel).symm

/-- Cross-dimension amplification equivalence implies equality in `SoficRepSpace G ω`. -/
theorem mk_eq_of_amplificationEquiv {Θ₁ Θ₂ : SoficRep G ω}
    (heq : SoficRep.AmplificationEquiv Θ₁ Θ₂) : mk Θ₁ = mk Θ₂ :=
  let ⟨r, _, hr, _, u, hconj⟩ := heq
  by rw [← mk_amplify Θ₁ r hr, ← mk_conj _ u, hconj, mk_amplify]

end QuotientSpace

end SoficRepSpace

section PermTwoWitnesses

variable {ι : Type*}

/-- Constant diagonal homomorphism `Equiv.Perm (Fin 2) →* UniversalSoficGroup ω (fun _ ↦ 2)`. -/
noncomputable def permTwoDiagHom (ω : Ultrafilter ι) :
    Equiv.Perm (Fin 2) →* UniversalSoficGroup ω (fun _ ↦ 2) where
  toFun σ := UniversalSoficGroup.mk fun _ ↦ σ
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `permTwoDiagHom`. -/
theorem permTwoDiagHom_def (ω : Ultrafilter ι) :
    permTwoDiagHom ω = ⟨⟨fun σ ↦ UniversalSoficGroup.mk fun _ ↦ σ, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `permTwoDiagHom` at `σ : Equiv.Perm (Fin 2)`. -/
@[simp, grind =]
theorem permTwoDiagHom_apply (ω : Ultrafilter ι) (σ : Equiv.Perm (Fin 2)) :
    permTwoDiagHom ω σ = UniversalSoficGroup.mk (fun _ ↦ σ) := rfl

/-- The constant diagonal homomorphism `permTwoDiagHom ω` on `Equiv.Perm (Fin 2)` is free in
trace. -/
theorem isFreeTraceHom_permTwoDiagHom (ω : Ultrafilter ι) :
    UniversalSoficGroup.IsFreeTraceHom (permTwoDiagHom ω) := by
  rw [UniversalSoficGroup.isFreeTraceHom_iff]
  intro σ hσ
  have hcard : (Finset.univ.filter fun x : Fin 2 ↦ σ x = x).card = 0 := by revert σ hσ; decide
  have hptr : σ.permTrace = 0 := by
    rw [Equiv.Perm.permTrace_fin_eq_card_fixed_div (by decide), hcard, Nat.cast_zero, zero_div]
  rw [permTwoDiagHom_apply, UniversalSoficGroup.tr_mk_eq_limUnder]
  simp only [hptr, Ultrafilter.limUnder_const]

/-- Non-vacuity witness: `Equiv.Perm (Fin 2)` admits a free-trace homomorphism along `ω`. -/
theorem exists_nontrivial_isFreeTraceHom (ω : Ultrafilter ι) :
    ∃ (G : Type) (instG : Group G), Nontrivial G ∧ ∃ (n : ι → ℕ)
      (φ : G →* UniversalSoficGroup ω n), @UniversalSoficGroup.IsFreeTraceHom G instG _ ω n φ :=
  ⟨Equiv.Perm (Fin 2), inferInstance, inferInstance, fun _ ↦ 2, permTwoDiagHom ω,
    isFreeTraceHom_permTwoDiagHom ω⟩

/-- Non-tautology witness: `1 : Equiv.Perm (Fin 2) →* UniversalSoficGroup ω (fun _ ↦ 2)` is not
free in trace. -/
theorem not_isFreeTraceHom_permTwo_one (ω : Ultrafilter ι) :
    ¬ UniversalSoficGroup.IsFreeTraceHom
        (1 : Equiv.Perm (Fin 2) →* UniversalSoficGroup ω (fun _ ↦ 2)) := by
  intro h
  have h0 := h.tr_eq_zero_of_ne_one (by decide : Equiv.swap (0 : Fin 2) 1 ≠ 1)
  simp only [MonoidHom.one_apply, UniversalSoficGroup.tr_one, one_ne_zero] at h0

/-- Non-tautology witness on a nontrivial group for `UniversalSoficGroup.IsFreeTraceHom`. -/
theorem exists_nontrivial_not_isFreeTraceHom (ω : Ultrafilter ι) :
    ∃ (G : Type) (instG : Group G), Nontrivial G ∧ ∃ (n : ι → ℕ)
      (φ : G →* UniversalSoficGroup ω n), ¬ @UniversalSoficGroup.IsFreeTraceHom G instG _ ω n φ :=
  ⟨Equiv.Perm (Fin 2), inferInstance, inferInstance, fun _ ↦ 2, 1,
    not_isFreeTraceHom_permTwo_one ω⟩

/-- Constant diagonal bundled free-trace sofic representation of `Equiv.Perm (Fin 2)`. -/
noncomputable def permTwoSoficRep (ω : Ultrafilter ι) : SoficRep (Equiv.Perm (Fin 2)) ω where
  deg _ := 2
  deg_pos _ := Nat.zero_lt_succ 1
  toHom := permTwoDiagHom ω
  isFreeTraceHom_toHom := isFreeTraceHom_permTwoDiagHom ω

/-- Definitional unfolding of `permTwoSoficRep`. -/
theorem permTwoSoficRep_def (ω : Ultrafilter ι) :
    permTwoSoficRep ω = ⟨fun _ ↦ 2, fun _ ↦ Nat.zero_lt_succ 1, permTwoDiagHom ω,
      isFreeTraceHom_permTwoDiagHom ω⟩ := rfl

/-- Coordinate degrees of `permTwoSoficRep ω` are identically `2`. -/
@[simp, grind =]
theorem permTwoSoficRep_deg (ω : Ultrafilter ι) (i : ι) : (permTwoSoficRep ω).deg i = 2 := rfl

/-- Underlying homomorphism of `permTwoSoficRep ω`. -/
@[simp, grind =]
theorem permTwoSoficRep_toHom (ω : Ultrafilter ι) :
    (permTwoSoficRep ω).toHom = permTwoDiagHom ω := rfl

/-- In `SoficRepSpace`, `[permTwoSoficRep ω]` assigns trace `0` to `Equiv.swap 0 1`. -/
theorem tr_mk_permTwoSoficRep_swap (ω : Ultrafilter ι) :
    (SoficRepSpace.mk (permTwoSoficRep ω)).tr (Equiv.swap 0 1) = 0 :=
  (permTwoSoficRep ω).tr_eq_zero_of_ne_one (by decide)

/-- Non-tautology witness for `SoficRep.AmplificationStep`: the `2`-fold amplification of
`permTwoSoficRep ω` does not step back to `permTwoSoficRep ω` in a single directed step. -/
theorem not_amplificationStep_amplify_two_permTwoSoficRep (ω : Ultrafilter ι) :
    ¬ SoficRep.AmplificationStep
        ((permTwoSoficRep ω).amplify (fun _ ↦ 2) (fun _ ↦ Nat.zero_lt_succ 1))
        (permTwoSoficRep ω) := by
  obtain ⟨i₀⟩ : Nonempty ι := Filter.nonempty_of_neBot (f := (ω : Filter ι))
  rw [SoficRep.amplificationStep_iff]
  rintro (⟨r, hr, h⟩ | ⟨u, h⟩)
  · have hi₀ := congr_arg (fun Θ ↦ Θ.deg i₀) h
    simp only [SoficRep.amplify_deg, permTwoSoficRep_deg] at hi₀
    have hr₀ := hr i₀; omega
  · have hi₀ := congr_arg (fun Θ ↦ Θ.deg i₀) h
    simp only [SoficRep.conj_deg, SoficRep.amplify_deg, permTwoSoficRep_deg] at hi₀; omega

end PermTwoWitnesses

section UltraproductSoficityCriterion

/-- Every group admitting a free-trace homomorphism into a universal sofic group along any
ultrafilter `ω : Ultrafilter ι` is sofic. -/
theorem UniversalSoficGroup.IsFreeTraceHom.isSofic {G : Type*} [Group G] {ι : Type*}
    {ω : Ultrafilter ι} {n : ι → ℕ} {φ : G →* UniversalSoficGroup ω n}
    (hφ : UniversalSoficGroup.IsFreeTraceHom φ) : Group.IsSofic G := by
  rw [Group.isSofic_iff]
  by_cases hsub : Subsingleton G
  · exact fun F _ hε ↦ ⟨1, fun _ ↦ 1, (Group.isSoficApprox_iff F _ _).mpr ⟨Nat.one_pos, rfl,
      fun _ _ _ _ ↦ by simpa only [mul_one, inv_one, Equiv.Perm.permTrace_one, sub_self] using hε,
      fun g _ hne ↦ False.elim (hne (Subsingleton.elim g 1))⟩⟩
  · classical
    have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨g₀, hg₀⟩ := exists_ne (1 : G)
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : PermSeq n, UniversalSoficGroup.mk a₀ = φ g₀ :=
      UniversalSoficGroup.ind (fun a ↦ ⟨a, rfl⟩) (φ g₀)
    have hd1 : UniversalSoficGroup.seqDist ω a₀ 1 = 1 := by
      have htr0 : (φ g₀).tr = 0 := hφ.tr_eq_zero_of_ne_one hg₀
      rw [← ha₀, UniversalSoficGroup.tr_def, ← UniversalSoficGroup.mk_one,
        UniversalSoficGroup.dist_mk] at htr0; linarith
    have hn_pos : ∀ᶠ i in (ω : Filter ι), 0 < n i := by
      have htend0 := UniversalSoficGroup.tendsto_seqDist ω a₀ 1
      rw [hd1] at htend0
      filter_upwards [htend0.eventually (lt_mem_nhds zero_lt_one)] with i hi
      rcases Nat.eq_zero_or_pos (n i) with h0 | hpos
      · have : IsEmpty (Fin (n i)) := ⟨fun x ↦ Nat.not_lt_zero x.val (h0 ▸ x.isLt)⟩
        rw [Equiv.Perm.normHammingDist_of_isEmpty] at hi
        exact absurd hi (lt_irrefl 0)
      · exact hpos
    intro F ε hε
    have hex_rep (g : G) : ∃ a : PermSeq n, UniversalSoficGroup.mk a = φ g :=
      UniversalSoficGroup.ind (fun a ↦ ⟨a, rfl⟩) (φ g)
    choose rep hrep using hex_rep
    let a : G → PermSeq n := fun g ↦ if g = 1 then 1 else rep g
    have hmk_a (g : G) : (UniversalSoficGroup.mk (a g) : UniversalSoficGroup ω n) = φ g := by
      dsimp only [a]; split_ifs with hg
      · rw [hg, map_one, UniversalSoficGroup.mk_one]
      · exact hrep g
    have hmul_ev : ∀ p : F × F, ∀ᶠ i in (ω : Filter ι),
        1 - ((a p.1.val i * a p.2.val i)⁻¹ * a (p.1.val * p.2.val) i).permTrace < ε := by
      rintro ⟨⟨g, _⟩, ⟨h, _⟩⟩
      have hd0 : UniversalSoficGroup.seqDist ω (a g * a h) (a (g * h)) = 0 :=
        UniversalSoficGroup.mk_eq_iff.mp <| by
          rw [UniversalSoficGroup.mk_mul, hmk_a, hmk_a, hmk_a, map_mul]
      have htend : Filter.Tendsto (fun i ↦ (a g i * a h i).normHammingDist (a (g * h) i))
          (ω : Filter ι) (nhds 0) := by
        rw [← hd0]; exact UniversalSoficGroup.tendsto_seqDist ω (a g * a h) (a (g * h))
      filter_upwards [htend.eventually (gt_mem_nhds hε)] with i hi
      rwa [Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist]
    have hfree_ev : ∀ g : F.erase 1, ∀ᶠ i in (ω : Filter ι), (a g.val i).permTrace < ε := by
      intro ⟨g, hg⟩
      have htr0 : (UniversalSoficGroup.mk (a g) : UniversalSoficGroup ω n).tr = 0 := by
        rw [hmk_a]; exact hφ.tr_eq_zero_of_ne_one (Finset.ne_of_mem_erase hg)
      rw [UniversalSoficGroup.tr_mk_eq_limUnder] at htr0
      have htend : Filter.Tendsto (fun i ↦ (a g i).permTrace) (ω : Filter ι) (nhds 0) := by
        rw [← htr0]
        exact Ultrafilter.tendsto_limUnder_of_eventually_mem_Icc ω
          (Filter.Eventually.of_forall fun i ↦ Equiv.Perm.permTrace_mem_Icc (a g i))
      exact htend.eventually (gt_mem_nhds hε)
    obtain ⟨i, hi_pos, hi_mul, hi_free⟩ :=
      (hn_pos.and ((Filter.eventually_all.mpr hmul_ev).and
        (Filter.eventually_all.mpr hfree_ev))).exists
    exact ⟨n i, fun g ↦ a g i, (Group.isSoficApprox_iff F ε _).mpr ⟨hi_pos, by simp [a],
      fun g hg h hh ↦ hi_mul (⟨g, hg⟩, ⟨h, hh⟩),
      fun g hg hne ↦ hi_free ⟨g, Finset.mem_erase.mpr ⟨hne, hg⟩⟩⟩⟩

/-- Every group admitting a bundled free-trace sofic representation `SoficRep G ω` is sofic. -/
theorem SoficRep.isSofic {G : Type*} [Group G] {ι : Type*} {ω : Ultrafilter ι}
    (Θ : SoficRep G ω) : Group.IsSofic G := Θ.isFreeTraceHom_toHom.isSofic

/-- Nonemptiness of `SoficRep G ω` along any ultrafilter `ω` implies `Group.IsSofic G`. -/
theorem Group.isSofic_of_nonempty_soficRep {G : Type*} [Group G] {ι : Type*}
    {ω : Ultrafilter ι} (h : Nonempty (SoficRep G ω)) : Group.IsSofic G :=
  let ⟨Θ⟩ := h; Θ.isSofic

/-- Every countable sofic group admits a bundled free-trace sofic representation along any free
ultrafilter `ω` on `ℕ`. -/
theorem Group.IsSofic.nonempty_soficRep {G : Type*} [Group G] [Countable G] (hG : Group.IsSofic G)
    {ω : Ultrafilter ℕ} (hω : ω.IsFree) : Nonempty (SoficRep G ω) := by
  classical
  obtain ⟨enum, henum⟩ := exists_surjective_nat G
  let F : ℕ → Finset G := fun k ↦ (Finset.range (k + 1)).image enum
  have hG' := (Group.isSofic_iff G).mp hG
  choose n σ hσ using fun k : ℕ ↦ hG' (F k) (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  let a : G → PermSeq n := fun g k ↦ σ k g
  have htend0 : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ha_one : UniversalSoficGroup.mk (a 1) = (1 : UniversalSoficGroup ω n) := by
    have ha1_eq : a 1 = 1 := funext fun k ↦ ((Group.isSoficApprox_iff _ _ _).mp (hσ k)).2.1
    rw [ha1_eq, UniversalSoficGroup.mk_one]
  have ha_mul (g h : G) :
      UniversalSoficGroup.mk (a (g * h)) =
        (UniversalSoficGroup.mk (a g) : UniversalSoficGroup ω n) *
          UniversalSoficGroup.mk (a h) := by
    rw [← UniversalSoficGroup.mk_mul, UniversalSoficGroup.mk_eq_iff,
      UniversalSoficGroup.seqDist_def]
    obtain ⟨kg, rfl⟩ := henum g; obtain ⟨kh, rfl⟩ := henum h
    have htend : Filter.Tendsto
        (fun k ↦ (a (enum kg * enum kh) k).normHammingDist (a (enum kg) k * a (enum kh) k))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero'
        (Filter.Eventually.of_forall fun _ ↦ Equiv.Perm.normHammingDist_nonneg _ _) ?_ htend0
      filter_upwards [Filter.eventually_ge_atTop (max kg kh)] with k hk
      have hkg : enum kg ∈ F k := Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
      have hkh : enum kh ∈ F k := Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
      rw [Equiv.Perm.normHammingDist_comm]
      exact ((hσ k).normHammingDist_lt hkg hkh).le
    exact hω.limUnder_eq_of_tendsto_atTop htend
  refine ⟨{
    deg := n
    deg_pos := fun k ↦ ((Group.isSoficApprox_iff _ _ _).mp (hσ k)).1
    toHom := ⟨⟨fun g ↦ UniversalSoficGroup.mk (a g), ha_one⟩, ha_mul⟩
    isFreeTraceHom_toHom := by
      rw [UniversalSoficGroup.isFreeTraceHom_iff]
      intro g hne
      change (UniversalSoficGroup.mk (a g) : UniversalSoficGroup ω n).tr = 0
      rw [UniversalSoficGroup.tr_mk_eq_limUnder]
      obtain ⟨kg, rfl⟩ := henum g
      have htend : Filter.Tendsto (fun k ↦ (a (enum kg) k).permTrace) Filter.atTop (nhds 0) := by
        refine squeeze_zero'
          (Filter.Eventually.of_forall fun _ ↦ Equiv.Perm.permTrace_nonneg _) ?_ htend0
        filter_upwards [Filter.eventually_ge_atTop kg] with k hk
        have hkg : enum kg ∈ F k := Finset.mem_image_of_mem enum (Finset.mem_range.mpr (by omega))
        exact (((Group.isSoficApprox_iff _ _ _).mp (hσ k)).2.2.2 (enum kg) hkg hne).le
      exact hω.limUnder_eq_of_tendsto_atTop htend }⟩

/-- For every countable group `G` and every free ultrafilter `ω` on `ℕ`, `G` is sofic if and only
if `SoficRep G ω` is nonempty. -/
theorem Group.isSofic_iff_nonempty_soficRep (G : Type*) [Group G] [Countable G]
    {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    Group.IsSofic G ↔ Nonempty (SoficRep G ω) :=
  ⟨fun hG ↦ hG.nonempty_soficRep hω, Group.isSofic_of_nonempty_soficRep⟩

end UltraproductSoficityCriterion

end
