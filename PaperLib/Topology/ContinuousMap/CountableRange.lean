module

public import PaperLib.Topology.Compactification.Banaschewski
public import PaperLib.Topology.Separation.PSpace

/-!
# Rings of Countable-Range Continuous Functions and $c$-Realcompact Spaces

For a topological space $X$, the subring $C_c(X) \subseteq C(X, \mathbb{R})$
(`ContinuousMap.countableRangeSubring`) consists of all continuous real-valued functions on $X$
whose image is countable. This module develops the ideal and residue-field theory of $C_c(X)$ and
the resulting notion of $c$-realcompact spaces (`TopologicalSpace.IsCRealcompact`) introduced by
Karamzadeh and Keshtkar:

- algebraic and lattice properties of $C_c(X)$: characterization of units via empty zero sets,
  the $z$-ideal property of every maximal ideal, positive/negative part decomposition, and clopen
  separation of disjoint zero sets of $C_c(X)$;
- the total order on the residue field $C_c(X)/M$ for any maximal ideal $M$, equivalence between
  real maximal ideals ($C_c(X)/M \simeq+* \mathbb{R}$) and Archimedean residue fields (absence of
  infinitely large elements), and Karamzadeh--Keshtkar's characterization of infinitely large
  residue classes $|M(f)|$ via unboundedness of $f$ on every $Z(g)$ ($g \in M$);
- for a zero-dimensional $T_1$ space $X$, the bijective correspondence between maximal ideals of
  $C_c(X)$ and points $p \in \beta_0 X$ via
  $M_c^p = \{f \in C_c(X) : p \in \mathrm{cl}_{\beta_0 X} Z(f)\}$, characterization of fixed
  maximal ideals via $p \in \eta_0(X)$, and characterization of real maximal ideals via
  $f^*(p) \ne \omega$ for all $f \in C(X, \mathbb{Z})$;
- fixed ideals (`TopologicalSpace.IsFixedIdeal`) and $c$-realcompact spaces
  (`TopologicalSpace.IsCRealcompact`).

## Main declarations

- `ContinuousMap.countableRangeSubring`, `ContinuousMap.countableRangeSubalgebra`,
  `ContinuousMap.mem_countableRangeSubring_iff`,
  `ContinuousMap.intCastCountableRange`, `ContinuousMap.clopenIndicatorCountableRange`: the
  ring and $\mathbb{R}$-algebra $C_c(X)$ and canonical elements.
- `ContinuousMap.countableRange_isUnit_iff_zeroSet_eq_empty`,
  `ContinuousMap.countableRange_zeroSet_nonempty_of_mem_ideal`,
  `ContinuousMap.countableRange_isZIdeal_of_isMaximal`,
  `ContinuousMap.posPartCountableRange`, `ContinuousMap.negPartCountableRange`,
  `ContinuousMap.exists_isClopen_sep_zeroSet_of_disjoint`: units, $z$-ideals, lattice parts, and
  clopen separation of zero sets.
- `ContinuousMap.QuotientNonneg`, `ContinuousMap.quotientNonneg_iff`,
  `ContinuousMap.quotientNonneg_total`, `ContinuousMap.quotientNonneg_antisymm`,
  `ContinuousMap.IsInfinitelyLargeQuotient`, `ContinuousMap.quotientAbs`,
  `ContinuousMap.isInfinitelyLarge_quotientAbs_iff_forall_zeroSet_unbounded`,
  `ContinuousMap.isRealMaximalIdeal_iff_not_exists_infinitelyLarge`: order structure and real
  maximal ideals of $C_c(X)/M$.
- `ContinuousMap.banaschewskiMaximalIdeal`,
  `ContinuousMap.banaschewskiMaximalIdeal_isMaximal`,
  `ContinuousMap.existsUnique_banaschewskiMaximalIdeal_eq`,
  `ContinuousMap.isFixedIdeal_banaschewskiMaximalIdeal_iff`,
  `ContinuousMap.isRealMaximalIdeal_banaschewskiMaximalIdeal_tfae`: Banaschewski parameterization
  and realness criterion for maximal ideals of $C_c(X)$.
- `TopologicalSpace.IsFixedIdeal`, `TopologicalSpace.IsCRealcompact`,
  `TopologicalSpace.IsCRealcompact.of_homeomorph`,
  `TopologicalSpace.isCRealcompact_nat`: $c$-realcompact topological spaces and witnesses.

## References

* Sudip Kumar Acharyya, Rakesh Bharati, Atasi Deb Ray, *Intrinsic characterizations of
  $C$-realcompact spaces*, arXiv:2007.05210 (2020) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology TopologicalSpace

namespace ContinuousMap

section SubringDef

variable (X : Type*) [TopologicalSpace X]

/-- The subring $C_c(X) \subseteq C(X, \mathbb{R})$ of continuous real-valued functions on $X$
having countable range. -/
def countableRangeSubring : Subring C(X, ℝ) where
  carrier := {f : C(X, ℝ) | (Set.range f).Countable}
  one_mem' := (Set.finite_singleton (1 : ℝ)).countable.mono (by rintro _ ⟨x, rfl⟩; simp)
  mul_mem' {f g} hf hg := by
    refine ((hf.prod hg).image (fun p : ℝ × ℝ ↦ p.1 * p.2)).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(f x, g x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
  zero_mem' := (Set.finite_singleton (0 : ℝ)).countable.mono (by rintro _ ⟨x, rfl⟩; simp)
  add_mem' {f g} hf hg := by
    refine ((hf.prod hg).image (fun p : ℝ × ℝ ↦ p.1 + p.2)).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(f x, g x), ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩, rfl⟩
  neg_mem' {f} hf := by
    refine (hf.image Neg.neg).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, ⟨x, rfl⟩, rfl⟩

/-- The $\mathbb{R}$-subalgebra $C_c(X) \subseteq C(X, \mathbb{R})$ of continuous real-valued
functions having countable range. -/
def countableRangeSubalgebra : Subalgebra ℝ C(X, ℝ) where
  carrier := {f : C(X, ℝ) | (Set.range f).Countable}
  mul_mem' hf hg := (countableRangeSubring X).mul_mem hf hg
  one_mem' := (countableRangeSubring X).one_mem
  add_mem' hf hg := (countableRangeSubring X).add_mem hf hg
  zero_mem' := (countableRangeSubring X).zero_mem
  algebraMap_mem' r :=
    (Set.finite_singleton r).countable.mono (by rintro _ ⟨x, rfl⟩; simp)

@[simp, grind =]
theorem mem_countableRangeSubring_iff {f : C(X, ℝ)} :
    f ∈ countableRangeSubring X ↔ (Set.range f).Countable :=
  Iff.rfl

@[simp, grind =]
theorem mem_countableRangeSubalgebra_iff {f : C(X, ℝ)} :
    f ∈ countableRangeSubalgebra X ↔ (Set.range f).Countable :=
  Iff.rfl

/-- Embed a continuous integer-valued function $f \in C(X, \mathbb{Z})$ into $C_c(X)$. -/
def intCastCountableRange (f : C(X, ℤ)) : countableRangeSubring X :=
  ⟨⟨fun x ↦ (f x : ℝ), continuous_of_discreteTopology.comp f.continuous⟩,
    (Set.countable_range (Int.cast : ℤ → ℝ)).mono (by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩)⟩

@[simp]
theorem coe_intCastCountableRange_apply (f : C(X, ℤ)) (x : X) :
    ((intCastCountableRange X f : C(X, ℝ)) x) = (f x : ℝ) := by
  unfold intCastCountableRange
  rfl

/-- Real-valued indicator function of a clopen subset $U \subseteq X$ as an element of $C_c(X)$. -/
noncomputable def clopenIndicatorCountableRange {U : Set X} (hU : IsClopen U) :
    countableRangeSubring X := by
  classical
  exact ⟨⟨U.indicator 1, by
    have heq : U.indicator (1 : X → ℝ) =
        (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ U.boolIndicator := by
      ext x; by_cases hx : x ∈ U <;> simp [Set.indicator, Set.boolIndicator, hx]
    rw [heq]
    exact continuous_of_discreteTopology.comp ((continuous_boolIndicator_iff_isClopen U).mpr hU)⟩,
    ((Set.finite_singleton (0 : ℝ)).insert (1 : ℝ)).countable.mono (by
      rintro _ ⟨x, rfl⟩
      by_cases hx : x ∈ U <;> simp [Set.indicator, hx])⟩

@[simp]
theorem coe_clopenIndicatorCountableRange_apply {U : Set X} (hU : IsClopen U) (x : X) :
    ((clopenIndicatorCountableRange X hU : C(X, ℝ)) x) = U.indicator 1 x := by
  unfold clopenIndicatorCountableRange
  rfl

end SubringDef

section UnitsAndIdeals

variable {X : Type*} [TopologicalSpace X]

/-- An element $f \in C_c(X)$ is a unit in $C_c(X)$ if and only if its zero set $Z(f)$ is empty. -/
theorem countableRange_isUnit_iff_zeroSet_eq_empty (f : countableRangeSubring X) :
    IsUnit f ↔ (f : C(X, ℝ)).zeroSet = ∅ := by
  constructor
  · rintro ⟨⟨u, v, huv, _⟩, rfl⟩
    ext x
    simp only [mem_zeroSet_iff, mem_empty_iff_false, iff_false]
    intro hux
    have h1 := congrArg (fun g : countableRangeSubring X ↦ (g : C(X, ℝ)) x) huv
    simp [hux] at h1
  · intro hz
    have hne : ∀ x : X, (f : C(X, ℝ)) x ≠ 0 := fun x hx ↦ by
      have : x ∈ (f : C(X, ℝ)).zeroSet := hx
      rw [hz] at this
      exact this
    let finv : C(X, ℝ) := ⟨fun x ↦ ((f : C(X, ℝ)) x)⁻¹, (f : C(X, ℝ)).continuous.inv₀ hne⟩
    have hcnt : finv ∈ countableRangeSubring X := by
      refine (f.property.image Inv.inv).mono ?_
      rintro _ ⟨x, rfl⟩
      exact ⟨(f : C(X, ℝ)) x, ⟨x, rfl⟩, rfl⟩
    refine ⟨⟨f, ⟨finv, hcnt⟩, ?_, ?_⟩, rfl⟩
    · ext x; simp [finv, mul_inv_cancel₀ (hne x)]
    · ext x; simp [finv, inv_mul_cancel₀ (hne x)]

/-- Every member of a proper ideal of $C_c(X)$ has nonempty zero set. -/
theorem countableRange_zeroSet_nonempty_of_mem_ideal {I : Ideal (countableRangeSubring X)}
    (hI : I ≠ ⊤) {f : countableRangeSubring X} (hf : f ∈ I) :
    (f : C(X, ℝ)).zeroSet.Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  exact hI (I.eq_top_of_isUnit_mem hf ((countableRange_isUnit_iff_zeroSet_eq_empty f).mpr hemp))

/-- Every maximal ideal of $C_c(X)$ is a $z$-ideal: if $g \in M$ and $Z(g) \subseteq Z(f)$,
then $f \in M$. -/
theorem countableRange_isZIdeal_of_isMaximal {M : Ideal (countableRangeSubring X)}
    (hM : M.IsMaximal) {f g : countableRangeSubring X} (hg : g ∈ M)
    (hsub : (g : C(X, ℝ)).zeroSet ⊆ (f : C(X, ℝ)).zeroSet) : f ∈ M := by
  by_contra hf
  have htop : M ⊔ Ideal.span {f} = ⊤ := hM.out.2 (M ⊔ Ideal.span {f})
    (lt_of_le_of_ne le_sup_left fun h ↦ hf (h ▸ Ideal.mem_sup_right (Ideal.subset_span rfl)))
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at htop
  obtain ⟨m, hm, s, hs, hms⟩ := htop
  rw [Ideal.mem_span_singleton] at hs
  obtain ⟨a, rfl⟩ := hs
  let k : countableRangeSubring X := g * g + m * m
  have hkM : k ∈ M := M.add_mem (M.mul_mem_left g hg) (M.mul_mem_left m hm)
  obtain ⟨x, hxk⟩ := countableRange_zeroSet_nonempty_of_mem_ideal hM.ne_top hkM
  have hkx0 : ((g : C(X, ℝ)) x) ^ 2 + ((m : C(X, ℝ)) x) ^ 2 = 0 := by
    simpa [k, sq] using hxk
  have hgx : (g : C(X, ℝ)) x = 0 := by nlinarith
  have hmx : (m : C(X, ℝ)) x = 0 := by nlinarith
  have hfx : (f : C(X, ℝ)) x = 0 := hsub hgx
  have h1 := congrArg (fun h : countableRangeSubring X ↦ (h : C(X, ℝ)) x) hms
  simp [hmx, hfx] at h1

/-- Pointwise positive part $f^+ = \max(f, 0)$ in $C_c(X)$. -/
def posPartCountableRange (f : countableRangeSubring X) : countableRangeSubring X :=
  ⟨⟨fun x ↦ max ((f : C(X, ℝ)) x) 0, (f : C(X, ℝ)).continuous.max continuous_const⟩, by
    refine (f.property.image (fun r : ℝ ↦ max r 0)).mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨(f : C(X, ℝ)) x, ⟨x, rfl⟩, rfl⟩⟩

/-- Pointwise negative part $f^- = \max(-f, 0)$ in $C_c(X)$. -/
def negPartCountableRange (f : countableRangeSubring X) : countableRangeSubring X :=
  posPartCountableRange (-f)

@[simp]
theorem coe_posPartCountableRange_apply (f : countableRangeSubring X) (x : X) :
    ((posPartCountableRange f : C(X, ℝ)) x) = max ((f : C(X, ℝ)) x) 0 := by
  unfold posPartCountableRange
  rfl

@[simp]
theorem coe_negPartCountableRange_apply (f : countableRangeSubring X) (x : X) :
    ((negPartCountableRange f : C(X, ℝ)) x) = max (-((f : C(X, ℝ)) x)) 0 := by
  unfold negPartCountableRange posPartCountableRange
  rfl

theorem posPart_sub_negPart (f : countableRangeSubring X) :
    posPartCountableRange f - negPartCountableRange f = f := by
  ext x
  simp only [AddSubgroupClass.coe_sub, sub_apply,
    coe_posPartCountableRange_apply, coe_negPartCountableRange_apply]
  rcases le_total ((f : C(X, ℝ)) x) 0 with h | h
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]

theorem posPart_mul_negPart (f : countableRangeSubring X) :
    posPartCountableRange f * negPartCountableRange f = 0 := by
  ext x
  simp only [Subring.coe_mul, mul_apply, ZeroMemClass.coe_zero,
    zero_apply, coe_posPartCountableRange_apply, coe_negPartCountableRange_apply]
  rcases le_total ((f : C(X, ℝ)) x) 0 with h | h
  · simp [max_eq_right h]
  · simp [max_eq_right (neg_nonpos.mpr h)]

/-- In any maximal (hence prime) ideal $M$ of $C_c(X)$, either $f^+ \in M$ or $f^- \in M$. -/
theorem posPart_mem_or_negPart_mem_of_isMaximal {M : Ideal (countableRangeSubring X)}
    (hM : M.IsMaximal) (f : countableRangeSubring X) :
    posPartCountableRange f ∈ M ∨ negPartCountableRange f ∈ M := by
  have hprod : posPartCountableRange f * negPartCountableRange f ∈ M := by
    rw [posPart_mul_negPart]; exact M.zero_mem
  exact hM.isPrime.mem_or_mem hprod

/-- Any two disjoint zero sets of elements of $C_c(X)$ can be separated by a clopen subset of
$X$. -/
theorem exists_isClopen_sep_zeroSet_of_disjoint {f₁ f₂ : countableRangeSubring X}
    (hdisj : Disjoint (f₁ : C(X, ℝ)).zeroSet (f₂ : C(X, ℝ)).zeroSet) :
    ∃ D : Set X, IsClopen D ∧ (f₁ : C(X, ℝ)).zeroSet ⊆ D ∧
      Disjoint D (f₂ : C(X, ℝ)).zeroSet := by
  let denom : countableRangeSubring X := f₁ * f₁ + f₂ * f₂
  have hdenom_z : (denom : C(X, ℝ)).zeroSet = ∅ := by
    ext x
    simp only [mem_zeroSet_iff, mem_empty_iff_false, iff_false]
    intro hx
    have hsq : ((f₁ : C(X, ℝ)) x) ^ 2 + ((f₂ : C(X, ℝ)) x) ^ 2 = 0 := by
      simpa [denom, sq] using hx
    have h1 : (f₁ : C(X, ℝ)) x = 0 := by nlinarith
    have h2 : (f₂ : C(X, ℝ)) x = 0 := by nlinarith
    exact disjoint_left.mp hdisj h1 h2
  obtain ⟨uinv, huinv⟩ := (countableRange_isUnit_iff_zeroSet_eq_empty denom).mpr hdenom_z
  let u : countableRangeSubring X := (f₁ * f₁) * ↑(uinv⁻¹)
  have huncnt : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    intro hcnt
    let φ : ℝ → ℝ := fun y ↦ 1 / 2 + y / (2 * (1 + |y|))
    have hφ_mem : ∀ y : ℝ, φ y ∈ Set.Ioo (0 : ℝ) 1 := by
      intro y
      have hpos : 0 < 2 * (1 + |y|) := by linarith [abs_nonneg y]
      have hlt : |y| < 1 + |y| := lt_one_add |y|
      have h1 : -(1 + |y|) < y := by linarith [neg_abs_le y]
      have h2 : y < 1 + |y| := lt_of_le_of_lt (le_abs_self y) hlt
      refine ⟨?_, ?_⟩
      · have : (-1 : ℝ) / 2 < y / (2 * (1 + |y|)) := by
          rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
        dsimp [φ]; linarith
      · have : y / (2 * (1 + |y|)) < 1 / 2 := by
          rw [div_lt_div_iff₀ hpos (by positivity)]; linarith
        dsimp [φ]; linarith
    have hφ_inj : Function.Injective φ := by
      intro y₁ y₂ heq
      have hpos₁ : 0 < 1 + |y₁| := by linarith [abs_nonneg y₁]
      have hpos₂ : 0 < 1 + |y₂| := by linarith [abs_nonneg y₂]
      have hd : y₁ / (1 + |y₁|) = y₂ / (1 + |y₂|) := by
        dsimp [φ] at heq
        have : y₁ / (2 * (1 + |y₁|)) = y₂ / (2 * (1 + |y₂|)) := by linarith
        field_simp [ne_of_gt hpos₁, ne_of_gt hpos₂] at this ⊢
        linarith
      have hmul : y₁ * (1 + |y₂|) = y₂ * (1 + |y₁|) := by
        rwa [div_eq_div_iff (ne_of_gt hpos₁) (ne_of_gt hpos₂)] at hd
      have habs : |y₁| * (1 + |y₂|) = |y₂| * (1 + |y₁|) := by
        have := congrArg abs hmul
        simpa [abs_mul, abs_of_pos hpos₁, abs_of_pos hpos₂] using this
      have habs_eq : |y₁| = |y₂| := by linarith
      rw [habs_eq] at hmul
      exact mul_right_cancel₀ (ne_of_gt hpos₂) hmul
    have huniv : (Set.univ : Set ℝ).Countable :=
      (hcnt.preimage hφ_inj).mono fun y _ ↦ hφ_mem y
    exact not_countable (Set.countable_univ_iff.mp huniv)
  have hex : ∃ r ∈ Set.Ioo (0 : ℝ) 1, r ∉ Set.range (u : C(X, ℝ)) := by
    by_contra hall
    push Not at hall
    exact huncnt (u.property.mono hall)
  obtain ⟨r, ⟨hr0, hr1⟩, hrnot⟩ := hex
  let D : Set X := (u : C(X, ℝ)) ⁻¹' Set.Iio r
  have hDeq : D = (u : C(X, ℝ)) ⁻¹' Set.Iic r := by
    ext x
    simp only [D, mem_preimage, mem_Iio, mem_Iic]
    refine ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hrnot ⟨x, heq⟩⟩
  have hDcl : IsClopen D := by
    refine ⟨?_, isOpen_Iio.preimage (u : C(X, ℝ)).continuous⟩
    rw [hDeq]
    exact isClosed_Iic.preimage (u : C(X, ℝ)).continuous
  have hu_denom : ∀ x : X, (u : C(X, ℝ)) x * (denom : C(X, ℝ)) x = ((f₁ : C(X, ℝ)) x) ^ 2 := by
    intro x
    have h1 := congrArg (fun g : countableRangeSubring X ↦ (g : C(X, ℝ)) x) uinv.inv_mul
    simp only [Subring.coe_mul, OneMemClass.coe_one, mul_apply,
      one_apply] at h1
    change ((f₁ : C(X, ℝ)) x * (f₁ : C(X, ℝ)) x) * (↑(uinv⁻¹) : C(X, ℝ)) x *
      (denom : C(X, ℝ)) x = ((f₁ : C(X, ℝ)) x) ^ 2
    calc ((f₁ : C(X, ℝ)) x * (f₁ : C(X, ℝ)) x) * (↑(uinv⁻¹) : C(X, ℝ)) x * (denom : C(X, ℝ)) x
        = ((f₁ : C(X, ℝ)) x) ^ 2 * ((↑(uinv⁻¹) : C(X, ℝ)) x * (denom : C(X, ℝ)) x) := by ring
      _ = ((f₁ : C(X, ℝ)) x) ^ 2 * 1 := by rw [← huinv, h1]
      _ = ((f₁ : C(X, ℝ)) x) ^ 2 := mul_one _
  have hdenom_pos : ∀ x : X, 0 < (denom : C(X, ℝ)) x := by
    intro x
    have hne : (denom : C(X, ℝ)) x ≠ 0 := by
      intro h0
      have : x ∈ (denom : C(X, ℝ)).zeroSet := h0
      rw [hdenom_z] at this
      exact this
    have hnn : 0 ≤ (denom : C(X, ℝ)) x := by
      change 0 ≤ (f₁ : C(X, ℝ)) x * (f₁ : C(X, ℝ)) x + (f₂ : C(X, ℝ)) x * (f₂ : C(X, ℝ)) x
      nlinarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  refine ⟨D, hDcl, ?_, ?_⟩
  · intro x hx1
    have hux0 : (u : C(X, ℝ)) x = 0 := by
      have hmul := hu_denom x
      have hx1' : (f₁ : C(X, ℝ)) x = 0 := hx1
      rw [hx1', zero_pow (by decide : 2 ≠ 0)] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (ne_of_gt (hdenom_pos x))
    change (u : C(X, ℝ)) x < r
    rwa [hux0]
  · rw [disjoint_left]
    intro x hxD hx2
    have hmul := hu_denom x
    have hx2' : (f₂ : C(X, ℝ)) x = 0 := hx2
    have hdeq : (denom : C(X, ℝ)) x = ((f₁ : C(X, ℝ)) x) ^ 2 := by
      change (f₁ : C(X, ℝ)) x * (f₁ : C(X, ℝ)) x + (f₂ : C(X, ℝ)) x * (f₂ : C(X, ℝ)) x = _
      rw [hx2']; ring
    rw [hdeq] at hmul
    have hux1 : (u : C(X, ℝ)) x = 1 := by
      have hdpos : 0 < ((f₁ : C(X, ℝ)) x) ^ 2 := by rw [← hdeq]; exact hdenom_pos x
      exact mul_right_cancel₀ (ne_of_gt hdpos) (hmul.trans (one_mul _).symm)
    have hlt : (u : C(X, ℝ)) x < r := hxD
    rw [hux1] at hlt
    linarith

end UnitsAndIdeals

section ResidueOrder

variable {X : Type*} [TopologicalSpace X]

/-- Nonnegativity predicate in the residue field $C_c(X)/M$ for a maximal ideal $M$:
$M(f) \ge 0$ if and only if there exists $g \in M$ such that $f \ge 0$ on $Z(g)$. -/
def QuotientNonneg (M : Ideal (countableRangeSubring X))
    (α : countableRangeSubring X ⧸ M) : Prop :=
  ∃ f : countableRangeSubring X, Ideal.Quotient.mk M f = α ∧
    ∃ g ∈ M, ∀ x ∈ (g : C(X, ℝ)).zeroSet, 0 ≤ (f : C(X, ℝ)) x

theorem quotientNonneg_iff {M : Ideal (countableRangeSubring X)} (_hM : M.IsMaximal)
    (f : countableRangeSubring X) :
    QuotientNonneg M (Ideal.Quotient.mk M f) ↔
      ∃ g ∈ M, ∀ x ∈ (g : C(X, ℝ)).zeroSet, 0 ≤ (f : C(X, ℝ)) x := by
  constructor
  · rintro ⟨f', hmk, g, hgM, hnn⟩
    have hsub : f' - f ∈ M := Ideal.Quotient.eq.mp hmk
    refine ⟨g * g + (f' - f) * (f' - f),
      M.add_mem (M.mul_mem_left g hgM) (M.mul_mem_left (f' - f) hsub), fun x hx ↦ ?_⟩
    have hsq : ((g : C(X, ℝ)) x) ^ 2 + ((f' : C(X, ℝ)) x - (f : C(X, ℝ)) x) ^ 2 = 0 := by
      simpa [sq] using hx
    have hgx : (g : C(X, ℝ)) x = 0 := by nlinarith
    have hfx : (f' : C(X, ℝ)) x = (f : C(X, ℝ)) x := by nlinarith
    rw [← hfx]
    exact hnn x hgx
  · intro h
    exact ⟨f, rfl, h⟩

/-- Totality of the order on $C_c(X)/M$: every residue class $\alpha$ satisfies
$\alpha \ge 0$ or $-\alpha \ge 0$. -/
theorem quotientNonneg_total {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal)
    (α : countableRangeSubring X ⧸ M) :
    QuotientNonneg M α ∨ QuotientNonneg M (-α) := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective α
  rcases posPart_mem_or_negPart_mem_of_isMaximal hM f with hp | hn
  · right
    rw [← map_neg, quotientNonneg_iff hM]
    refine ⟨posPartCountableRange f, hp, fun x hx ↦ ?_⟩
    have hmax : max ((f : C(X, ℝ)) x) 0 = 0 := hx
    have hle : (f : C(X, ℝ)) x ≤ 0 := max_le_iff.mp (le_of_eq hmax) |>.1
    simpa using neg_nonneg.mpr hle
  · left
    rw [quotientNonneg_iff hM]
    refine ⟨negPartCountableRange f, hn, fun x hx ↦ ?_⟩
    have hmax : max (-((f : C(X, ℝ)) x)) 0 = 0 := hx
    have hle : -((f : C(X, ℝ)) x) ≤ 0 := max_le_iff.mp (le_of_eq hmax) |>.1
    linarith

/-- Antisymmetry of the order on $C_c(X)/M$: if $\alpha \ge 0$ and $-\alpha \ge 0$, then
$\alpha = 0$. -/
theorem quotientNonneg_antisymm {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal)
    {α : countableRangeSubring X ⧸ M} (h1 : QuotientNonneg M α)
    (h2 : QuotientNonneg M (-α)) : α = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective α
  rw [quotientNonneg_iff hM] at h1
  rw [← map_neg, quotientNonneg_iff hM] at h2
  obtain ⟨g₁, hg₁, hnn₁⟩ := h1
  obtain ⟨g₂, hg₂, hnn₂⟩ := h2
  have hfM : f ∈ M := by
    refine countableRange_isZIdeal_of_isMaximal hM
      (M.add_mem (M.mul_mem_left g₁ hg₁) (M.mul_mem_left g₂ hg₂)) fun x hx ↦ ?_
    have hsq : ((g₁ : C(X, ℝ)) x) ^ 2 + ((g₂ : C(X, ℝ)) x) ^ 2 = 0 := by simpa [sq] using hx
    have hx₁ : x ∈ (g₁ : C(X, ℝ)).zeroSet := by change (g₁ : C(X, ℝ)) x = 0; nlinarith
    have hx₂ : x ∈ (g₂ : C(X, ℝ)).zeroSet := by change (g₂ : C(X, ℝ)) x = 0; nlinarith
    have ha := hnn₁ x hx₁
    have hb := hnn₂ x hx₂
    change (f : C(X, ℝ)) x = 0
    simp only [NegMemClass.coe_neg, neg_apply] at hb
    linarith
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hfM

/-- Absolute value $|M(f)|$ in the totally ordered residue field $C_c(X)/M$. -/
noncomputable def quotientAbs (M : Ideal (countableRangeSubring X))
    (α : countableRangeSubring X ⧸ M) : countableRangeSubring X ⧸ M := by
  classical
  exact if QuotientNonneg M α then α else -α

/-- An element $\alpha \in C_c(X)/M$ is *infinitely large* if $\alpha \ge n + 1$ for every
$n \in \mathbb{N}$ (equivalently $\alpha > n$ for every $n \in \mathbb{N}$). -/
def IsInfinitelyLargeQuotient (M : Ideal (countableRangeSubring X))
    (α : countableRangeSubring X ⧸ M) : Prop :=
  ∀ n : ℕ, QuotientNonneg M (α - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M))

/-- Karamzadeh--Keshtkar Proposition 2.3: for a maximal ideal $M$ of $C_c(X)$ and $f \in C_c(X)$,
$|M(f)|$ is infinitely large in $C_c(X)/M$ if and only if $f$ is unbounded on $Z(g)$ for every
$g \in M$. -/
theorem isInfinitelyLarge_quotientAbs_iff_forall_zeroSet_unbounded
    {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal) (f : countableRangeSubring X) :
    IsInfinitelyLargeQuotient M (quotientAbs M (Ideal.Quotient.mk M f)) ↔
      ∀ g ∈ M, ¬ Bornology.IsBounded ((f : X → ℝ) '' (g : C(X, ℝ)).zeroSet) := by
  classical
  constructor
  · intro hinf g hgM hbnd
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hbnd
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hstep := hinf n
    by_cases hpos : QuotientNonneg M (Ideal.Quotient.mk M f)
    · simp only [quotientAbs, hpos, ↓reduceIte] at hstep
      have heq : Ideal.Quotient.mk M f - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) =
          Ideal.Quotient.mk M (f - ((n + 1 : ℕ) : countableRangeSubring X)) := by simp
      rw [heq, quotientNonneg_iff hM] at hstep
      obtain ⟨g', hg'M, hnn⟩ := hstep
      obtain ⟨x, hx⟩ := countableRange_zeroSet_nonempty_of_mem_ideal hM.ne_top
        (M.add_mem (M.mul_mem_left g hgM) (M.mul_mem_left g' hg'M))
      have hsq : ((g : C(X, ℝ)) x) ^ 2 + ((g' : C(X, ℝ)) x) ^ 2 = 0 := by simpa [sq] using hx
      have hgx : x ∈ (g : C(X, ℝ)).zeroSet := by change (g : C(X, ℝ)) x = 0; nlinarith
      have hg'x : x ∈ (g' : C(X, ℝ)).zeroSet := by change (g' : C(X, ℝ)) x = 0; nlinarith
      have hball := Metric.mem_closedBall.mp (hR ⟨x, hgx, rfl⟩)
      rw [dist_zero_right, Real.norm_eq_abs] at hball
      have hle : 0 ≤ (f : C(X, ℝ)) x - ((n : ℝ) + 1) := by simpa using hnn x hg'x
      have habs : (f : C(X, ℝ)) x ≤ R := (le_abs_self _).trans hball
      linarith
    · simp only [quotientAbs, hpos, ↓reduceIte] at hstep
      have heq : -Ideal.Quotient.mk M f - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) =
          Ideal.Quotient.mk M (-f - ((n + 1 : ℕ) : countableRangeSubring X)) := by simp
      rw [heq, quotientNonneg_iff hM] at hstep
      obtain ⟨g', hg'M, hnn⟩ := hstep
      obtain ⟨x, hx⟩ := countableRange_zeroSet_nonempty_of_mem_ideal hM.ne_top
        (M.add_mem (M.mul_mem_left g hgM) (M.mul_mem_left g' hg'M))
      have hsq : ((g : C(X, ℝ)) x) ^ 2 + ((g' : C(X, ℝ)) x) ^ 2 = 0 := by simpa [sq] using hx
      have hgx : x ∈ (g : C(X, ℝ)).zeroSet := by change (g : C(X, ℝ)) x = 0; nlinarith
      have hg'x : x ∈ (g' : C(X, ℝ)).zeroSet := by change (g' : C(X, ℝ)) x = 0; nlinarith
      have hball := Metric.mem_closedBall.mp (hR ⟨x, hgx, rfl⟩)
      rw [dist_zero_right, Real.norm_eq_abs] at hball
      have hle : 0 ≤ -((f : C(X, ℝ)) x) - ((n : ℝ) + 1) := by simpa using hnn x hg'x
      have habs : -((f : C(X, ℝ)) x) ≤ R := (neg_le_abs _).trans hball
      linarith
  · intro hunb n
    by_cases hpos : QuotientNonneg M (Ideal.Quotient.mk M f)
    · simp only [quotientAbs, hpos, ↓reduceIte]
      have heq : Ideal.Quotient.mk M f - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) =
          Ideal.Quotient.mk M (f - ((n + 1 : ℕ) : countableRangeSubring X)) := by simp
      rw [heq]
      rcases quotientNonneg_total hM
        (Ideal.Quotient.mk M (f - ((n + 1 : ℕ) : countableRangeSubring X))) with h1 | h2
      · exact h1
      · exfalso
        rw [← map_neg, quotientNonneg_iff hM] at h2
        rw [quotientNonneg_iff hM] at hpos
        obtain ⟨g₁, hg₁, hnn₁⟩ := hpos
        obtain ⟨g₂, hg₂, hnn₂⟩ := h2
        let g := g₁ * g₁ + g₂ * g₂
        refine hunb g (M.add_mem (M.mul_mem_left g₁ hg₁) (M.mul_mem_left g₂ hg₂)) ?_
        rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
        refine ⟨(n + 1 : ℝ), ?_⟩
        rintro _ ⟨x, hxg, rfl⟩
        have hsq : ((g₁ : C(X, ℝ)) x) ^ 2 + ((g₂ : C(X, ℝ)) x) ^ 2 = 0 := by
          simpa [g, sq] using hxg
        have hx₁ : x ∈ (g₁ : C(X, ℝ)).zeroSet := by change (g₁ : C(X, ℝ)) x = 0; nlinarith
        have hx₂ : x ∈ (g₂ : C(X, ℝ)).zeroSet := by change (g₂ : C(X, ℝ)) x = 0; nlinarith
        have ha := hnn₁ x hx₁
        have hb : 0 ≤ -((f : C(X, ℝ)) x - ((n : ℝ) + 1)) := by simpa using hnn₂ x hx₂
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        constructor <;> linarith
    · simp only [quotientAbs, hpos, ↓reduceIte]
      have heq : -Ideal.Quotient.mk M f - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) =
          Ideal.Quotient.mk M (-f - ((n + 1 : ℕ) : countableRangeSubring X)) := by simp
      rw [heq]
      rcases quotientNonneg_total hM
        (Ideal.Quotient.mk M (-f - ((n + 1 : ℕ) : countableRangeSubring X))) with h1 | h2
      · exact h1
      · exfalso
        rw [← map_neg, quotientNonneg_iff hM] at h2
        have hneg : QuotientNonneg M (-Ideal.Quotient.mk M f) :=
          (quotientNonneg_total hM _).resolve_left hpos
        rw [← map_neg, quotientNonneg_iff hM] at hneg
        obtain ⟨g₁, hg₁, hnn₁⟩ := hneg
        obtain ⟨g₂, hg₂, hnn₂⟩ := h2
        let g := g₁ * g₁ + g₂ * g₂
        refine hunb g (M.add_mem (M.mul_mem_left g₁ hg₁) (M.mul_mem_left g₂ hg₂)) ?_
        rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
        refine ⟨(n + 1 : ℝ), ?_⟩
        rintro _ ⟨x, hxg, rfl⟩
        have hsq : ((g₁ : C(X, ℝ)) x) ^ 2 + ((g₂ : C(X, ℝ)) x) ^ 2 = 0 := by
          simpa [g, sq] using hxg
        have hx₁ : x ∈ (g₁ : C(X, ℝ)).zeroSet := by change (g₁ : C(X, ℝ)) x = 0; nlinarith
        have hx₂ : x ∈ (g₂ : C(X, ℝ)).zeroSet := by change (g₂ : C(X, ℝ)) x = 0; nlinarith
        have ha : 0 ≤ -((f : C(X, ℝ)) x) := by simpa using hnn₁ x hx₁
        have hb : 0 ≤ -(-((f : C(X, ℝ)) x) - ((n : ℝ) + 1)) := by simpa using hnn₂ x hx₂
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
        constructor <;> linarith

private lemma quotientNonneg_add {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal)
    {α β : countableRangeSubring X ⧸ M} (h1 : QuotientNonneg M α)
    (h2 : QuotientNonneg M β) : QuotientNonneg M (α + β) := by
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective β
  rw [quotientNonneg_iff hM] at h1 h2
  rw [← map_add, quotientNonneg_iff hM]
  obtain ⟨g₁, hg₁, hnn₁⟩ := h1
  obtain ⟨g₂, hg₂, hnn₂⟩ := h2
  refine ⟨g₁ * g₁ + g₂ * g₂,
    M.add_mem (M.mul_mem_left g₁ hg₁) (M.mul_mem_left g₂ hg₂), fun x hx ↦ ?_⟩
  have hsq : ((g₁ : C(X, ℝ)) x) ^ 2 + ((g₂ : C(X, ℝ)) x) ^ 2 = 0 := by simpa [sq] using hx
  have hx₁ : x ∈ (g₁ : C(X, ℝ)).zeroSet := by change (g₁ : C(X, ℝ)) x = 0; nlinarith
  have hx₂ : x ∈ (g₂ : C(X, ℝ)).zeroSet := by change (g₂ : C(X, ℝ)) x = 0; nlinarith
  have ha := hnn₁ x hx₁
  have hb := hnn₂ x hx₂
  change 0 ≤ (f₁ : C(X, ℝ)) x + (f₂ : C(X, ℝ)) x
  linarith

private lemma quotientNonneg_mul {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal)
    {α β : countableRangeSubring X ⧸ M} (h1 : QuotientNonneg M α)
    (h2 : QuotientNonneg M β) : QuotientNonneg M (α * β) := by
  obtain ⟨f₁, rfl⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨f₂, rfl⟩ := Ideal.Quotient.mk_surjective β
  rw [quotientNonneg_iff hM] at h1 h2
  rw [← map_mul, quotientNonneg_iff hM]
  obtain ⟨g₁, hg₁, hnn₁⟩ := h1
  obtain ⟨g₂, hg₂, hnn₂⟩ := h2
  refine ⟨g₁ * g₁ + g₂ * g₂,
    M.add_mem (M.mul_mem_left g₁ hg₁) (M.mul_mem_left g₂ hg₂), fun x hx ↦ ?_⟩
  have hsq : ((g₁ : C(X, ℝ)) x) ^ 2 + ((g₂ : C(X, ℝ)) x) ^ 2 = 0 := by simpa [sq] using hx
  have hx₁ : x ∈ (g₁ : C(X, ℝ)).zeroSet := by change (g₁ : C(X, ℝ)) x = 0; nlinarith
  have hx₂ : x ∈ (g₂ : C(X, ℝ)).zeroSet := by change (g₂ : C(X, ℝ)) x = 0; nlinarith
  exact mul_nonneg (hnn₁ x hx₁) (hnn₂ x hx₂)

private def constCountableRange (r : ℝ) :
    countableRangeSubring X :=
  ⟨ContinuousMap.const X r, (Set.finite_singleton r).countable.mono (by rintro _ ⟨x, rfl⟩; simp)⟩

private def constQuotHom
    (M : Ideal (countableRangeSubring X)) : ℝ →+* (countableRangeSubring X ⧸ M) where
  toFun r := Ideal.Quotient.mk M (constCountableRange r)
  map_one' := by
    have : (constCountableRange (X := X) 1) = 1 := by ext x; rfl
    rw [this, map_one]
  map_mul' a b := by
    have : (constCountableRange (X := X) (a * b)) =
        constCountableRange a * constCountableRange b := by
      ext x; rfl
    rw [this, map_mul]
  map_zero' := by
    have : (constCountableRange (X := X) 0) = 0 := by ext x; rfl
    rw [this, map_zero]
  map_add' a b := by
    have : (constCountableRange (X := X) (a + b)) =
        constCountableRange a + constCountableRange b := by
      ext x; rfl
    rw [this, map_add]

private lemma quotientNonneg_const_iff {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal)
    (r : ℝ) : QuotientNonneg M (constQuotHom M r) ↔ 0 ≤ r := by
  dsimp [constQuotHom]
  rw [quotientNonneg_iff hM]
  constructor
  · rintro ⟨g, hgM, hnn⟩
    obtain ⟨x, hx⟩ := countableRange_zeroSet_nonempty_of_mem_ideal hM.ne_top hgM
    exact hnn x hx
  · intro hr
    exact ⟨0, M.zero_mem, fun _ _ ↦ hr⟩

/-- A maximal ideal $M$ of $C_c(X)$ is real ($C_c(X)/M \simeq+* \mathbb{R}$) if and only if
$C_c(X)/M$ contains no infinitely large element. -/
theorem isRealMaximalIdeal_iff_not_exists_infinitelyLarge
    {M : Ideal (countableRangeSubring X)} (hM : M.IsMaximal) :
    Nonempty ((countableRangeSubring X ⧸ M) ≃+* ℝ) ↔
      ¬ ∃ α : countableRangeSubring X ⧸ M, IsInfinitelyLargeQuotient M α := by
  classical
  have : M.IsMaximal := hM
  let : Field (countableRangeSubring X ⧸ M) := Ideal.Quotient.field M
  constructor
  · rintro ⟨ψ⟩ ⟨α, hα⟩
    have hnonneg_map : ∀ β : countableRangeSubring X ⧸ M, QuotientNonneg M β → 0 ≤ ψ β := by
      intro β hβ
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective β
      rw [quotientNonneg_iff hM] at hβ
      obtain ⟨g, hgM, hnn⟩ := hβ
      let s : countableRangeSubring X :=
        ⟨⟨fun x ↦ Real.sqrt (max ((f : C(X, ℝ)) x) 0),
          ((f : C(X, ℝ)).continuous.max continuous_const).sqrt⟩, by
          refine (f.property.image (fun r : ℝ ↦ Real.sqrt (max r 0))).mono ?_
          rintro _ ⟨x, rfl⟩
          exact ⟨(f : C(X, ℝ)) x, ⟨x, rfl⟩, rfl⟩⟩
      have heq : Ideal.Quotient.mk M f = Ideal.Quotient.mk M (s * s) := by
        symm
        rw [Ideal.Quotient.eq]
        refine countableRange_isZIdeal_of_isMaximal hM hgM fun x hx ↦ ?_
        have hfx : 0 ≤ (f : C(X, ℝ)) x := hnn x hx
        change ((s : C(X, ℝ)) x) * ((s : C(X, ℝ)) x) - (f : C(X, ℝ)) x = (0 : ℝ)
        have hsq : Real.sqrt ((f : C(X, ℝ)) x) * Real.sqrt ((f : C(X, ℝ)) x) =
            (f : C(X, ℝ)) x := Real.mul_self_sqrt hfx
        simpa [s, max_eq_left hfx] using sub_eq_zero.mpr hsq
      rw [heq, map_mul, map_mul]
      exact mul_self_nonneg (ψ (Ideal.Quotient.mk M s))
    obtain ⟨n, hn⟩ := exists_nat_gt (ψ α)
    have hstep := hnonneg_map _ (hα n)
    rw [map_sub, map_natCast, Nat.cast_add, Nat.cast_one] at hstep
    linarith
  · intro hno
    have hmul_abs : ∀ β : countableRangeSubring X ⧸ M, β ≠ 0 →
        quotientAbs M β * quotientAbs M β⁻¹ = 1 := by
      intro β hβ0
      by_cases h1 : QuotientNonneg M β
      · have h2 : QuotientNonneg M β⁻¹ := by
          rcases quotientNonneg_total hM β⁻¹ with hpos | hneg
          · exact hpos
          · exfalso
            have hm := quotientNonneg_mul hM h1 hneg
            rw [mul_neg, mul_inv_cancel₀ hβ0] at hm
            have h1' : QuotientNonneg M (-constQuotHom M 1) := by simpa using hm
            have hle := (quotientNonneg_const_iff hM (-1)).mp (by simpa using h1')
            linarith
        simp [quotientAbs, h1, h2, mul_inv_cancel₀ hβ0]
      · have h1' : QuotientNonneg M (-β) := (quotientNonneg_total hM β).resolve_left h1
        have h2' : QuotientNonneg M (-β⁻¹) := by
          rcases quotientNonneg_total hM β⁻¹ with hpos | hneg
          · exfalso
            have hm := quotientNonneg_mul hM h1' hpos
            rw [neg_mul, mul_inv_cancel₀ hβ0] at hm
            have hle := (quotientNonneg_const_iff hM (-1)).mp (by simpa using hm)
            linarith
          · exact hneg
        have h2 : ¬ QuotientNonneg M β⁻¹ := fun hpos ↦ by
          have : β⁻¹ = 0 := quotientNonneg_antisymm hM hpos h2'
          exact inv_ne_zero hβ0 this
        simp [quotientAbs, h1, h2, mul_inv_cancel₀ hβ0]
    let S : (countableRangeSubring X ⧸ M) → Set ℝ :=
      fun α ↦ {r : ℝ | QuotientNonneg M (α - constQuotHom M r)}
    have hS_ne : ∀ α, (S α).Nonempty := by
      intro α
      have hnot : ¬ IsInfinitelyLargeQuotient M (-α) := fun hinf ↦ hno ⟨-α, hinf⟩
      simp only [IsInfinitelyLargeQuotient, not_forall] at hnot
      obtain ⟨n, hn⟩ := hnot
      refine ⟨-((n + 1 : ℕ) : ℝ), ?_⟩
      have hpos := (quotientNonneg_total hM
        (-α - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M))).resolve_left hn
      have heq : -(-α - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M)) =
          α - constQuotHom M (-((n + 1 : ℕ) : ℝ)) := by
        rw [map_neg, map_natCast]; ring
      dsimp [S]
      rw [← heq]
      exact hpos
    have hS_bdd : ∀ α, BddAbove (S α) := by
      intro α
      have hnot : ¬ IsInfinitelyLargeQuotient M α := fun hinf ↦ hno ⟨α, hinf⟩
      simp only [IsInfinitelyLargeQuotient, not_forall] at hnot
      obtain ⟨n, hn⟩ := hnot
      refine ⟨((n + 1 : ℕ) : ℝ), fun r hr ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      have hc : QuotientNonneg M (constQuotHom M (r - ((n + 1 : ℕ) : ℝ))) :=
        (quotientNonneg_const_iff hM _).mpr (by linarith)
      have hsum := quotientNonneg_add hM hr hc
      have heq : α - constQuotHom M r + constQuotHom M (r - ((n + 1 : ℕ) : ℝ)) =
          α - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) := by
        rw [map_sub, map_natCast]; ring
      rw [heq] at hsum
      exact hn hsum
    let ψ : (countableRangeSubring X ⧸ M) → ℝ := fun α ↦ sSup (S α)
    have hsurj : Function.Surjective (constQuotHom (X := X) M) := by
      intro α
      refine ⟨ψ α, ?_⟩
      by_contra hne
      let β := α - constQuotHom M (ψ α)
      have hβ0 : β ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      have hnot_inv : ¬ IsInfinitelyLargeQuotient M (quotientAbs M β⁻¹) :=
        fun hinf ↦ hno ⟨quotientAbs M β⁻¹, hinf⟩
      simp only [IsInfinitelyLargeQuotient, not_forall] at hnot_inv
      obtain ⟨n, hn⟩ := hnot_inv
      have hinv_le : QuotientNonneg M
          (((n + 1 : ℕ) : countableRangeSubring X ⧸ M) - quotientAbs M β⁻¹) := by
        have := (quotientNonneg_total hM
          (quotientAbs M β⁻¹ - ((n + 1 : ℕ) : countableRangeSubring X ⧸ M))).resolve_left hn
        simpa [neg_sub] using this
      let ε : ℝ := 1 / ((n + 2 : ℕ) : ℝ)
      have hε : 0 < ε := by positivity
      obtain ⟨r, hrS, hlt_r⟩ := exists_lt_of_lt_csSup (hS_ne α) (sub_lt_self (ψ α) hε)
      have hlow : QuotientNonneg M (β + constQuotHom M ε) := by
        have hc : QuotientNonneg M (constQuotHom M (r - (ψ α - ε))) :=
          (quotientNonneg_const_iff hM _).mpr (by linarith)
        have hsum := quotientNonneg_add hM hrS hc
        have heq : α - constQuotHom M r + constQuotHom M (r - (ψ α - ε)) =
            β + constQuotHom M ε := by
          dsimp [β]; rw [map_sub, map_sub]; ring
        rwa [heq] at hsum
      have hnot_high : ψ α + ε ∉ S α := fun hmem ↦
        not_le_of_gt (lt_add_of_pos_right (ψ α) hε) (le_csSup (hS_bdd α) hmem)
      have hhigh : QuotientNonneg M (constQuotHom M ε - β) := by
        have := (quotientNonneg_total hM (α - constQuotHom M (ψ α + ε))).resolve_left hnot_high
        have heq : -(α - constQuotHom M (ψ α + ε)) = constQuotHom M ε - β := by
          dsimp [β]; rw [map_add]; ring
        rwa [heq] at this
      have habs_le : QuotientNonneg M (constQuotHom M ε - quotientAbs M β) := by
        by_cases hβp : QuotientNonneg M β
        · simp only [quotientAbs, hβp, ↓reduceIte]
          exact hhigh
        · simpa [quotientAbs, hβp, sub_neg_eq_add, add_comm] using hlow
      have habs_nn : QuotientNonneg M (quotientAbs M β) := by
        by_cases hβp : QuotientNonneg M β
        · simp [quotientAbs, hβp]
        · simpa [quotientAbs, hβp] using (quotientNonneg_total hM β).resolve_left hβp
      have hinv_nn : QuotientNonneg M (quotientAbs M β⁻¹) := by
        by_cases hβp : QuotientNonneg M β⁻¹
        · simp [quotientAbs, hβp]
        · simpa [quotientAbs, hβp] using (quotientNonneg_total hM β⁻¹).resolve_left hβp
      have hp1 : QuotientNonneg M ((constQuotHom M ε - quotientAbs M β) *
          ((n + 1 : ℕ) : countableRangeSubring X ⧸ M)) := by
        have h := quotientNonneg_mul hM habs_le
          ((quotientNonneg_const_iff hM ((n + 1 : ℕ) : ℝ)).mpr (by positivity))
        rwa [map_natCast] at h
      have hp2 := quotientNonneg_mul hM habs_nn hinv_le
      have htot := quotientNonneg_add hM hp1 hp2
      have hident : (constQuotHom M ε - quotientAbs M β) *
          ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) +
          quotientAbs M β *
          (((n + 1 : ℕ) : countableRangeSubring X ⧸ M) - quotientAbs M β⁻¹) =
          constQuotHom M (ε * ((n + 1 : ℕ) : ℝ) - 1) := by
        rw [map_sub, map_mul, map_one, map_natCast]
        have h1 := hmul_abs β hβ0
        calc (constQuotHom M ε - quotientAbs M β) *
              ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) +
              quotientAbs M β *
              (((n + 1 : ℕ) : countableRangeSubring X ⧸ M) - quotientAbs M β⁻¹)
            = constQuotHom M ε * ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) -
              quotientAbs M β * quotientAbs M β⁻¹ := by ring
          _ = constQuotHom M ε * ((n + 1 : ℕ) : countableRangeSubring X ⧸ M) - 1 := by rw [h1]
      rw [hident, quotientNonneg_const_iff hM] at htot
      have hlt1 : ε * ((n + 1 : ℕ) : ℝ) < 1 := by
        dsimp [ε]
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]
        push_cast
        linarith
      linarith
    exact ⟨(RingEquiv.ofBijective (constQuotHom M)
      ⟨(constQuotHom M).injective, hsurj⟩).symm⟩

end ResidueOrder

section BanaschewskiIdeals

variable {X : Type*} [TopologicalSpace X]

/-- For a zero-dimensional $T_0$ space $X$ and a point $p \in \beta_0 X$, the maximal ideal
$M_c^p = \{f \in C_c(X) : p \in \mathrm{cl}_{\beta_0 X}(\eta_0(Z(f)))\}$ of $C_c(X)$. -/
def banaschewskiMaximalIdeal (p : Banaschewski X) : Ideal (countableRangeSubring X) where
  carrier := {f : countableRangeSubring X |
    p ∈ closure (banaschewskiUnit X '' (f : C(X, ℝ)).zeroSet)}
  zero_mem' := by
    have hz : ((0 : countableRangeSubring X) : C(X, ℝ)).zeroSet = Set.univ := by
      ext x; simp
    change p ∈ closure (banaschewskiUnit X '' _)
    rw [hz, Set.image_univ, denseRange_banaschewskiUnit.closure_range]
    trivial
  add_mem' {f g} hf hg := by
    change p ∈ closure (banaschewskiUnit X '' ((f + g : countableRangeSubring X) : C(X, ℝ)).zeroSet)
    by_contra hnot
    have hsub_inter : (f : C(X, ℝ)).zeroSet ∩ (g : C(X, ℝ)).zeroSet ⊆
        ((f + g : countableRangeSubring X) : C(X, ℝ)).zeroSet := by
      intro x ⟨hfx, hgx⟩
      change (f : C(X, ℝ)) x + (g : C(X, ℝ)) x = 0
      have h1 : (f : C(X, ℝ)) x = 0 := hfx
      have h2 : (g : C(X, ℝ)) x = 0 := hgx
      linarith
    have hnot_inter : p ∉ closure (banaschewskiUnit X ''
        ((f : C(X, ℝ)).zeroSet ∩ (g : C(X, ℝ)).zeroSet)) :=
      fun hmem ↦ hnot (closure_mono (Set.image_mono hsub_inter) hmem)
    obtain ⟨W, hWcl, hpW, hWdisj⟩ := exists_isClopen_mem_of_isOpen
      isClosed_closure.isOpen_compl hnot_inter
    let C : Set X := banaschewskiUnit X ⁻¹' W
    have hC : IsClopen C := hWcl.preimage continuous_banaschewskiUnit
    let eCc : countableRangeSubring X := clopenIndicatorCountableRange X hC.compl
    let f₁ : countableRangeSubring X := f * f + eCc
    let f₂ : countableRangeSubring X := g * g + eCc
    have hz₁ : (f₁ : C(X, ℝ)).zeroSet = (f : C(X, ℝ)).zeroSet ∩ C := by
      ext x
      simp only [mem_zeroSet_iff, Subring.coe_add, Subring.coe_mul, add_apply,
        mul_apply, coe_clopenIndicatorCountableRange_apply, eCc, f₁,
        Set.mem_inter_iff, C, Set.mem_preimage]
      by_cases hxW : banaschewskiUnit X x ∈ W
      · simp [hxW]
      · have hnn : 0 ≤ (f : C(X, ℝ)) x * (f : C(X, ℝ)) x := mul_self_nonneg _
        simp [hxW]
        linarith
    have hz₂ : (f₂ : C(X, ℝ)).zeroSet = (g : C(X, ℝ)).zeroSet ∩ C := by
      ext x
      simp only [mem_zeroSet_iff, Subring.coe_add, Subring.coe_mul, add_apply,
        mul_apply, coe_clopenIndicatorCountableRange_apply, eCc, f₂,
        Set.mem_inter_iff, C, Set.mem_preimage]
      by_cases hxW : banaschewskiUnit X x ∈ W
      · simp [hxW]
      · have hnn : 0 ≤ (g : C(X, ℝ)) x * (g : C(X, ℝ)) x := mul_self_nonneg _
        simp [hxW]
        linarith
    have hdisj12 : Disjoint (f₁ : C(X, ℝ)).zeroSet (f₂ : C(X, ℝ)).zeroSet := by
      rw [hz₁, hz₂, Set.disjoint_left]
      intro x ⟨hxf, hxC⟩ ⟨hxg, _⟩
      have hmem_cl : banaschewskiUnit X x ∈
          closure (banaschewskiUnit X '' ((f : C(X, ℝ)).zeroSet ∩ (g : C(X, ℝ)).zeroSet)) :=
        subset_closure ⟨x, ⟨hxf, hxg⟩, rfl⟩
      exact hWdisj hxC hmem_cl
    obtain ⟨D, hDcl, hsubD, hdisjD⟩ := exists_isClopen_sep_zeroSet_of_disjoint hdisj12
    have hp_cl1 : p ∈ closure (banaschewskiUnit X '' (f₁ : C(X, ℝ)).zeroSet) := by
      rw [hz₁, mem_closure_iff_nhds]
      intro V hV
      obtain ⟨_, hxVW, ⟨x, hxf, rfl⟩⟩ := mem_closure_iff_nhds.mp hf
        (V ∩ W) (Filter.inter_mem hV (hWcl.isOpen.mem_nhds hpW))
      exact ⟨banaschewskiUnit X x, hxVW.1, ⟨x, ⟨hxf, hxVW.2⟩, rfl⟩⟩
    have hp_cl2 : p ∈ closure (banaschewskiUnit X '' (f₂ : C(X, ℝ)).zeroSet) := by
      rw [hz₂, mem_closure_iff_nhds]
      intro V hV
      obtain ⟨_, hxVW, ⟨x, hxg, rfl⟩⟩ := mem_closure_iff_nhds.mp hg
        (V ∩ W) (Filter.inter_mem hV (hWcl.isOpen.mem_nhds hpW))
      exact ⟨banaschewskiUnit X x, hxVW.1, ⟨x, ⟨hxg, hxVW.2⟩, rfl⟩⟩
    have hpD : p ∈ closure (banaschewskiUnit X '' D) :=
      closure_mono (Set.image_mono hsubD) hp_cl1
    have hpDc : p ∈ closure (banaschewskiUnit X '' Dᶜ) :=
      closure_mono (Set.image_mono hdisjD.subset_compl_left) hp_cl2
    exact Set.disjoint_left.mp
      (disjoint_closure_banaschewskiUnit_of_isClopen hDcl hDcl.compl disjoint_compl_right)
      hpD hpDc
  smul_mem' c {f} hf := by
    change p ∈ closure (banaschewskiUnit X '' ((c • f : countableRangeSubring X) : C(X, ℝ)).zeroSet)
    refine closure_mono (Set.image_mono fun x hx ↦ ?_) hf
    change (c : C(X, ℝ)) x * (f : C(X, ℝ)) x = 0
    have hfx : (f : C(X, ℝ)) x = 0 := hx
    simp [hfx]

theorem mem_banaschewskiMaximalIdeal_iff (p : Banaschewski X) (f : countableRangeSubring X) :
    f ∈ banaschewskiMaximalIdeal p ↔
      p ∈ closure (banaschewskiUnit X '' (f : C(X, ℝ)).zeroSet) :=
  Iff.rfl

/-- Every ideal $M_c^p$ ($p \in \beta_0 X$) is a maximal ideal of $C_c(X)$. -/
theorem banaschewskiMaximalIdeal_isMaximal (p : Banaschewski X) :
    (banaschewskiMaximalIdeal p).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 ↦ ?_, fun J f hMJ hfM hfJ ↦ ?_⟩
  · have hz : ((1 : countableRangeSubring X) : C(X, ℝ)).zeroSet = ∅ := by
      ext x; simp
    change p ∈ closure (banaschewskiUnit X '' _) at h1
    rw [hz, Set.image_empty, closure_empty] at h1
    exact h1
  · obtain ⟨W, hWcl, hpW, hWdisj⟩ := exists_isClopen_mem_of_isOpen
      isClosed_closure.isOpen_compl hfM
    let C : Set X := banaschewskiUnit X ⁻¹' W
    have hC : IsClopen C := hWcl.preimage continuous_banaschewskiUnit
    let eCc : countableRangeSubring X := clopenIndicatorCountableRange X hC.compl
    have heCc_z : (eCc : C(X, ℝ)).zeroSet = C := by
      ext x
      simp only [mem_zeroSet_iff, coe_clopenIndicatorCountableRange_apply, eCc, C, Set.mem_preimage]
      by_cases hxW : banaschewskiUnit X x ∈ W
      · simp [hxW]
      · simp [hxW]
    have heCc_mem : eCc ∈ banaschewskiMaximalIdeal p := by
      rw [mem_banaschewskiMaximalIdeal_iff, heCc_z, mem_closure_iff_nhds]
      intro V hV
      obtain ⟨_, ⟨x, rfl⟩, hxVW⟩ := denseRange_banaschewskiUnit.inter_nhds_nonempty
        (Filter.inter_mem hV (hWcl.isOpen.mem_nhds hpW))
      exact ⟨banaschewskiUnit X x, hxVW.1, ⟨x, hxVW.2, rfl⟩⟩
    let u : countableRangeSubring X := f * f + eCc
    have hu_z : (u : C(X, ℝ)).zeroSet = ∅ := by
      ext x
      simp only [mem_zeroSet_iff, Set.mem_empty_iff_false, iff_false, Subring.coe_add,
        Subring.coe_mul, add_apply, mul_apply,
        coe_clopenIndicatorCountableRange_apply, eCc, u]
      by_cases hxW : banaschewskiUnit X x ∈ W
      · have hxCc : x ∉ Cᶜ := by simp [C, hxW]
        rw [Set.indicator_of_notMem hxCc, add_zero, mul_self_eq_zero]
        intro hfx
        exact hWdisj hxW (subset_closure ⟨x, hfx, rfl⟩)
      · have hxCc : x ∈ Cᶜ := by simp [C, hxW]
        have hnn : 0 ≤ (f : C(X, ℝ)) x * (f : C(X, ℝ)) x := mul_self_nonneg _
        simp [Set.indicator_of_mem hxCc]
        linarith
    have hu_unit : IsUnit u := (countableRange_isUnit_iff_zeroSet_eq_empty u).mpr hu_z
    have hu_J : u ∈ J := J.add_mem (J.mul_mem_left f hfJ) (hMJ heCc_mem)
    exact (Ideal.eq_top_iff_one J).mp (J.eq_top_of_isUnit_mem hu_J hu_unit)

/-- The assignment $p \mapsto M_c^p$ is a bijection from $\beta_0 X$ onto the set of all maximal
ideals of $C_c(X)$. -/
theorem existsUnique_banaschewskiMaximalIdeal_eq {M : Ideal (countableRangeSubring X)}
    (hM : M.IsMaximal) : ∃! p : Banaschewski X, banaschewskiMaximalIdeal p = M := by
  classical
  have hfip : ∀ s : Finset (countableRangeSubring X), (↑s : Set (countableRangeSubring X)) ⊆ M →
      (⋂ f ∈ s, closure (banaschewskiUnit X '' (f : C(X, ℝ)).zeroSet)).Nonempty := by
    intro s hs
    let g : countableRangeSubring X := ∑ f ∈ s, f * f
    have hgM : g ∈ M := M.sum_mem fun f hf ↦ M.mul_mem_left f (hs hf)
    obtain ⟨x, hxg⟩ := countableRange_zeroSet_nonempty_of_mem_ideal hM.ne_top hgM
    refine ⟨banaschewskiUnit X x, Set.mem_iInter₂.mpr fun f hfs ↦ subset_closure ⟨x, ?_, rfl⟩⟩
    change (f : C(X, ℝ)) x = 0
    have hsum0 : ∑ f' ∈ s, ((f' : C(X, ℝ)) x) ^ 2 = 0 := by
      have : ((g : C(X, ℝ)) x) = 0 := hxg
      simpa [g, sq] using this
    have hle : ((f : C(X, ℝ)) x) ^ 2 ≤ ∑ f' ∈ s, ((f' : C(X, ℝ)) x) ^ 2 :=
      Finset.single_le_sum (fun (f' : countableRangeSubring X) _ ↦
        sq_nonneg (((f' : C(X, ℝ)) x))) hfs
    have hsq0 : ((f : C(X, ℝ)) x) ^ 2 = 0 := le_antisymm (hsum0 ▸ hle) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  obtain ⟨p, hp⟩ := IsCompact.inter_iInter_nonempty (s := Set.univ) isCompact_univ
    (fun (f : {f : countableRangeSubring X // f ∈ M}) ↦
      closure (banaschewskiUnit X '' ((f : countableRangeSubring X) : C(X, ℝ)).zeroSet))
    (fun _ ↦ isClosed_closure)
    fun s ↦ by
      obtain ⟨p, hp⟩ := hfip
        (s.image fun a : {f : countableRangeSubring X // f ∈ M} ↦ (a : countableRangeSubring X))
        (by
          simp only [Finset.coe_image]
          rintro _ ⟨a, _, rfl⟩
          exact a.property)
      refine ⟨p, Set.mem_univ p, Set.mem_iInter₂.mpr
        fun (a : {f : countableRangeSubring X // f ∈ M}) ha ↦ ?_⟩
      exact Set.mem_iInter₂.mp hp (a : countableRangeSubring X) (Finset.mem_image_of_mem _ ha)
  have hle : M ≤ banaschewskiMaximalIdeal p := fun f hf ↦ by
    exact Set.mem_iInter.mp hp.2 ⟨f, hf⟩
  have heq : banaschewskiMaximalIdeal p = M := (hM.eq_of_le
    (banaschewskiMaximalIdeal_isMaximal p).ne_top hle).symm
  refine ⟨p, heq, fun q hq ↦ ?_⟩
  by_contra hne
  obtain ⟨W, hWcl, hqW, hpW⟩ := exists_isClopen_mem_of_isOpen
    (isClosed_singleton.isOpen_compl) hne
  let C : Set X := banaschewskiUnit X ⁻¹' W
  have hC : IsClopen C := hWcl.preimage continuous_banaschewskiUnit
  let eCc : countableRangeSubring X := clopenIndicatorCountableRange X hC.compl
  have heCc_z : (eCc : C(X, ℝ)).zeroSet = C := by
    ext x
    simp only [mem_zeroSet_iff, coe_clopenIndicatorCountableRange_apply, eCc, C, Set.mem_preimage]
    by_cases hxW : banaschewskiUnit X x ∈ W
    · simp [hxW]
    · simp [hxW]
  have hq_mem : eCc ∈ banaschewskiMaximalIdeal q := by
    rw [mem_banaschewskiMaximalIdeal_iff, heCc_z, mem_closure_iff_nhds]
    intro V hV
    obtain ⟨_, ⟨x, rfl⟩, hxVW⟩ := denseRange_banaschewskiUnit.inter_nhds_nonempty
      (Filter.inter_mem hV (hWcl.isOpen.mem_nhds hqW))
    exact ⟨banaschewskiUnit X x, hxVW.1, ⟨x, hxVW.2, rfl⟩⟩
  have hp_not : eCc ∉ banaschewskiMaximalIdeal p := by
    rw [mem_banaschewskiMaximalIdeal_iff, heCc_z]
    intro hpcl
    have hsubW : closure (banaschewskiUnit X '' C) ⊆ W :=
      closure_minimal (Set.image_subset_iff.mpr fun x hx ↦ hx) hWcl.isClosed
    exact hpW (hsubW hpcl) rfl
  rw [hq, ← heq] at hq_mem
  exact hp_not hq_mem

/-- Characterization of fixed maximal ideals of $C_c(X)$: $M_c^p$ is fixed if and only if
$p \in \eta_0(X)$. -/
theorem isFixedIdeal_banaschewskiMaximalIdeal_iff [ZeroDimensionalSpace X]
    (p : Banaschewski X) :
    (∃ x : X, ∀ f ∈ banaschewskiMaximalIdeal p, (f : C(X, ℝ)) x = 0) ↔
      p ∈ Set.range (banaschewskiUnit X) := by
  constructor
  · rintro ⟨x, hx⟩
    have hle : banaschewskiMaximalIdeal p ≤ banaschewskiMaximalIdeal (banaschewskiUnit X x) := by
      intro f hf
      rw [mem_banaschewskiMaximalIdeal_iff]
      exact subset_closure ⟨x, hx f hf, rfl⟩
    have heq : banaschewskiMaximalIdeal p = banaschewskiMaximalIdeal (banaschewskiUnit X x) :=
      (banaschewskiMaximalIdeal_isMaximal p).eq_of_le
        (banaschewskiMaximalIdeal_isMaximal _).ne_top hle
    obtain ⟨q, _, huniq⟩ := existsUnique_banaschewskiMaximalIdeal_eq
      (banaschewskiMaximalIdeal_isMaximal p)
    have hpq : p = q := huniq p rfl
    have hxq : banaschewskiUnit X x = q := huniq (banaschewskiUnit X x) heq.symm
    exact ⟨x, hxq.trans hpq.symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x, fun f hf ↦ ?_⟩
    have hx_mem :
        x ∈ banaschewskiUnit X ⁻¹' closure (banaschewskiUnit X '' (f : C(X, ℝ)).zeroSet) := hf
    rw [← (isInducing_banaschewskiUnit (X := X)).closure_eq_preimage_closure_image,
      (f : C(X, ℝ)).isClosed_zeroSet.closure_eq] at hx_mem
    exact hx_mem

/-- Characterization of real maximal ideals $M_c^p$ ($p \in \beta_0 X$):
(1) $M_c^p$ is real ($C_c(X)/M_c^p \simeq+* \mathbb{R}$);
(2) $f^*(p) \ne \omega$ in $\mathrm{OnePoint}(\mathbb{Z})$ for every $f \in C(X, \mathbb{Z})$;
(3) $|M_c^p(f)|$ is not infinitely large in $C_c(X)/M_c^p$ for every $f \in C(X, \mathbb{Z})$. -/
theorem isRealMaximalIdeal_banaschewskiMaximalIdeal_tfae (p : Banaschewski X) :
    List.TFAE [
      Nonempty ((countableRangeSubring X ⧸ banaschewskiMaximalIdeal p) ≃+* ℝ),
      ∀ f : C(X, ℤ), banaschewskiOnePointExtend f p ≠ OnePoint.infty,
      ∀ f : C(X, ℤ), ¬ IsInfinitelyLargeQuotient (banaschewskiMaximalIdeal p)
        (quotientAbs (banaschewskiMaximalIdeal p)
          (Ideal.Quotient.mk (banaschewskiMaximalIdeal p) (intCastCountableRange X f)))
    ] := by
  classical
  have hM := banaschewskiMaximalIdeal_isMaximal p
  tfae_have 1 → 3 := by
    rw [isRealMaximalIdeal_iff_not_exists_infinitelyLarge hM]
    intro hno f hinf
    exact hno ⟨_, hinf⟩
  tfae_have 3 → 2 := by
    intro hno f hinf
    refine hno f ((isInfinitelyLarge_quotientAbs_iff_forall_zeroSet_unbounded hM _).mpr ?_)
    intro g hgM hbnd
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hbnd
    obtain ⟨N, hN⟩ := exists_nat_gt R
    let S : Set ℤ := ↑(Finset.Icc (-(N : ℤ)) (N : ℤ))
    have hS_sub : f '' (g : C(X, ℝ)).zeroSet ⊆ S := by
      rintro _ ⟨x, hxg, rfl⟩
      have hball := Metric.mem_closedBall.mp (hR ⟨x, hxg, rfl⟩)
      rw [dist_zero_right, Real.norm_eq_abs, abs_le] at hball
      simp only [coe_intCastCountableRange_apply] at hball
      have h1 : -(N : ℝ) ≤ (f x : ℝ) := by linarith [hball.1, hN]
      have h2 : (f x : ℝ) ≤ (N : ℝ) := by linarith [hball.2, hN]
      simp only [S, Finset.coe_Icc, Set.mem_Icc]
      refine ⟨?_, ?_⟩
      · exact Int.cast_le.mp (by exact_mod_cast h1)
      · exact Int.cast_le.mp (by exact_mod_cast h2)
    let K : Set (OnePoint ℤ) := ((↑) : ℤ → OnePoint ℤ) '' S
    have hKcl : IsClosed K :=
      OnePoint.isClosed_image_coe.mpr ⟨isClosed_discrete S, Finset.finite_toSet _ |>.isCompact⟩
    have hsubK : banaschewskiUnit X '' (g : C(X, ℝ)).zeroSet ⊆
        (banaschewskiOnePointExtend f) ⁻¹' K := by
      rintro _ ⟨x, hxg, rfl⟩
      simp only [Set.mem_preimage, banaschewskiOnePointExtend_banaschewskiUnit]
      exact ⟨f x, hS_sub ⟨x, hxg, rfl⟩, rfl⟩
    have hpK : p ∈ (banaschewskiOnePointExtend f) ⁻¹' K :=
      closure_minimal hsubK (hKcl.preimage (banaschewskiOnePointExtend f).continuous) hgM
    rw [Set.mem_preimage, hinf] at hpK
    obtain ⟨k, _, hk⟩ := hpK
    exact OnePoint.coe_ne_infty k hk
  tfae_have 2 → 1 := by
    intro hfin
    rw [isRealMaximalIdeal_iff_not_exists_infinitelyLarge hM]
    rintro ⟨α, hh_inf⟩
    obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective α
    have hpos_h : QuotientNonneg (banaschewskiMaximalIdeal p)
        (Ideal.Quotient.mk (banaschewskiMaximalIdeal p) h) := by
      rcases quotientNonneg_total hM (Ideal.Quotient.mk (banaschewskiMaximalIdeal p) h) with
        hp | hn
      · exact hp
      · exfalso
        have h0 := hh_inf 0
        have hsum := quotientNonneg_add hM hn h0
        have heq : -Ideal.Quotient.mk (banaschewskiMaximalIdeal p) h +
            (Ideal.Quotient.mk (banaschewskiMaximalIdeal p) h -
              ((0 + 1 : ℕ) : countableRangeSubring X ⧸ banaschewskiMaximalIdeal p)) =
            -constQuotHom (banaschewskiMaximalIdeal p) 1 := by
          rw [map_one]; ring
        rw [heq] at hsum
        have hle := (quotientNonneg_const_iff hM (-1)).mp (by simpa using hsum)
        linarith
    have habs_eq_mk : quotientAbs (banaschewskiMaximalIdeal p)
        (Ideal.Quotient.mk (banaschewskiMaximalIdeal p) h) =
        Ideal.Quotient.mk (banaschewskiMaximalIdeal p) h := by
      simp [quotientAbs, hpos_h]
    rw [← habs_eq_mk] at hh_inf
    have hunb := (isInfinitelyLarge_quotientAbs_iff_forall_zeroSet_unbounded hM h).mp hh_inf
    have huncnt : ∀ n : ℤ, ∃ r ∈ Set.Ioo (n : ℝ) ((n : ℝ) + 1),
        r ∉ Set.range (h : C(X, ℝ)) := by
      intro n
      by_contra hall
      push Not at hall
      have hsub : Set.Ioo (0 : ℝ) 1 ⊆ (fun y : ℝ ↦ y - (n : ℝ)) '' Set.range (h : C(X, ℝ)) := by
        intro t ht
        refine ⟨t + (n : ℝ), hall (t + (n : ℝ)) ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
      have hcnt : (Set.Ioo (0 : ℝ) 1).Countable := (h.property.image _).mono hsub
      let φ : ℝ → ℝ := fun y ↦ 1 / 2 + y / (2 * (1 + |y|))
      have hφ_mem : ∀ y : ℝ, φ y ∈ Set.Ioo (0 : ℝ) 1 := by
        intro y
        have hpos : 0 < 2 * (1 + |y|) := by linarith [abs_nonneg y]
        have hlt : |y| < 1 + |y| := lt_one_add |y|
        have h1 : -(1 + |y|) < y := by linarith [neg_abs_le y]
        have h2 : y < 1 + |y| := lt_of_le_of_lt (le_abs_self y) hlt
        rw [Set.mem_Ioo]
        refine ⟨?_, ?_⟩
        · have : (-1 : ℝ) / 2 < y / (2 * (1 + |y|)) := by
            rw [div_lt_div_iff₀ (by positivity) hpos]; linarith
          dsimp [φ]; linarith
        · have : y / (2 * (1 + |y|)) < 1 / 2 := by
            rw [div_lt_div_iff₀ hpos (by positivity)]; linarith
          dsimp [φ]; linarith
      have hφ_inj : Function.Injective φ := by
        intro y₁ y₂ heq
        have hpos₁ : 0 < 1 + |y₁| := by linarith [abs_nonneg y₁]
        have hpos₂ : 0 < 1 + |y₂| := by linarith [abs_nonneg y₂]
        have hd : y₁ / (1 + |y₁|) = y₂ / (1 + |y₂|) := by
          dsimp [φ] at heq
          have : y₁ / (2 * (1 + |y₁|)) = y₂ / (2 * (1 + |y₂|)) := by linarith
          field_simp [ne_of_gt hpos₁, ne_of_gt hpos₂] at this ⊢
          linarith
        have hmul : y₁ * (1 + |y₂|) = y₂ * (1 + |y₁|) :=
          (div_eq_div_iff (ne_of_gt hpos₁) (ne_of_gt hpos₂)).mp hd
        have habs : |y₁| * (1 + |y₂|) = |y₂| * (1 + |y₁|) := by
          have := congrArg abs hmul
          simpa [abs_mul, abs_of_pos hpos₁, abs_of_pos hpos₂] using this
        have habs_eq : |y₁| = |y₂| := by linarith
        rw [habs_eq] at hmul
        exact mul_right_cancel₀ (ne_of_gt hpos₂) hmul
      exact not_countable (Set.countable_univ_iff.mp
        ((hcnt.preimage hφ_inj).mono fun y _ ↦ hφ_mem y))
    choose r hr_ioo hr_not using huncnt
    have hr_mono : StrictMono r := by
      intro a b hab
      have h1 : r a < (a : ℝ) + 1 := (hr_ioo a).2
      have h2 : (b : ℝ) < r b := (hr_ioo b).1
      have h3 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hab
      linarith
    let f_raw : X → ℤ := fun x ↦
      if (h : C(X, ℝ)) x < r ⌊(h : C(X, ℝ)) x⌋ then ⌊(h : C(X, ℝ)) x⌋
      else ⌊(h : C(X, ℝ)) x⌋ + 1
    have hf_bounds :
        ∀ x : X, r (f_raw x - 1) < (h : C(X, ℝ)) x ∧ (h : C(X, ℝ)) x < r (f_raw x) := by
      intro x
      dsimp only [f_raw]
      set y := (h : C(X, ℝ)) x
      set k := ⌊y⌋
      have hfl : (k : ℝ) ≤ y := Int.floor_le y
      have hlt : y < (k : ℝ) + 1 := Int.lt_floor_add_one y
      by_cases hy : y < r k
      · have hif : (if y < r k then k else k + 1) = k := ite_eq_left_iff.mpr fun h' ↦ absurd hy h'
        rw [hif]
        refine ⟨?_, hy⟩
        have h1 : r (k - 1) < ((k - 1 : ℤ) : ℝ) + 1 := (hr_ioo (k - 1)).2
        push_cast at h1
        linarith
      · have hif : (if y < r k then k else k + 1) = k + 1 :=
          ite_eq_right_iff.mpr fun h' ↦ absurd h' hy
        rw [hif]
        have hne : y ≠ r k := fun heq ↦ hr_not k ⟨x, heq⟩
        refine ⟨?_, ?_⟩
        · simpa using lt_of_le_of_ne (not_lt.mp hy) hne.symm
        · have h1 : ((k + 1 : ℤ) : ℝ) < r (k + 1) := (hr_ioo (k + 1)).1
          push_cast at h1
          linarith
    have hf_pre : ∀ n : ℤ, f_raw ⁻¹' {n} = (h : C(X, ℝ)) ⁻¹' Set.Ioo (r (n - 1)) (r n) := by
      intro n
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioo]
      refine ⟨fun hfn ↦ hfn ▸ hf_bounds x, fun hioo ↦ ?_⟩
      obtain ⟨hlow, hhigh⟩ := hf_bounds x
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : f_raw x ≤ n - 1 := Int.le_sub_one_of_lt hlt
        have : r (f_raw x) ≤ r (n - 1) := hr_mono.monotone hle
        linarith
      · have hle : n ≤ f_raw x - 1 := Int.le_sub_one_of_lt hgt
        have : r n ≤ r (f_raw x - 1) := hr_mono.monotone hle
        linarith
    let f : C(X, ℤ) := ⟨f_raw, continuous_discrete_rng.mpr fun n ↦ by
      rw [hf_pre n]
      exact isOpen_Ioo.preimage (h : C(X, ℝ)).continuous⟩
    have hp_fin := hfin f
    cases hval : banaschewskiOnePointExtend f p with
    | infty => exact absurd hval hp_fin
    | coe k =>
      have hopen_k : IsOpen ({(k : OnePoint ℤ)} : Set (OnePoint ℤ)) := by
        have h := OnePoint.isOpen_image_coe.mpr (isOpen_discrete ({k} : Set ℤ))
        rwa [Set.image_singleton] at h
      obtain ⟨W, hWcl, hpW, hWsub⟩ := exists_isClopen_mem_of_isOpen
        (hopen_k.preimage (banaschewskiOnePointExtend f).continuous) hval
      let C : Set X := banaschewskiUnit X ⁻¹' W
      have hC : IsClopen C := hWcl.preimage continuous_banaschewskiUnit
      let eCc : countableRangeSubring X := clopenIndicatorCountableRange X hC.compl
      have heCc_z : (eCc : C(X, ℝ)).zeroSet = C := by
        ext x
        simp only [mem_zeroSet_iff, coe_clopenIndicatorCountableRange_apply, eCc, C,
          Set.mem_preimage]
        by_cases hxW : banaschewskiUnit X x ∈ W
        · simp [hxW]
        · simp [hxW]
      have heCc_mem : eCc ∈ banaschewskiMaximalIdeal p := by
        rw [mem_banaschewskiMaximalIdeal_iff, heCc_z, mem_closure_iff_nhds]
        intro V hV
        obtain ⟨_, ⟨x, rfl⟩, hxVW⟩ := denseRange_banaschewskiUnit.inter_nhds_nonempty
          (Filter.inter_mem hV (hWcl.isOpen.mem_nhds hpW))
        exact ⟨banaschewskiUnit X x, hxVW.1, ⟨x, hxVW.2, rfl⟩⟩
      refine hunb eCc heCc_mem ?_
      rw [Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ))]
      refine ⟨|(k : ℝ)| + 2, ?_⟩
      rintro _ ⟨x, hxg, rfl⟩
      rw [heCc_z] at hxg
      have hfx_eq : f_raw x = k := by
        have hmem : banaschewskiOnePointExtend f (banaschewskiUnit X x) ∈
            ({(k : OnePoint ℤ)} : Set (OnePoint ℤ)) := hWsub hxg
        rw [banaschewskiOnePointExtend_banaschewskiUnit, Set.mem_singleton_iff] at hmem
        exact OnePoint.coe_injective hmem
      obtain ⟨hlow, hhigh⟩ := hf_bounds x
      rw [hfx_eq] at hlow hhigh
      have h1 : ((k - 1 : ℤ) : ℝ) < r (k - 1) := (hr_ioo (k - 1)).1
      have h2 : r k < (k : ℝ) + 1 := (hr_ioo k).2
      push_cast at h1
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [neg_abs_le (k : ℝ), le_abs_self (k : ℝ)]
  tfae_finish

end BanaschewskiIdeals

end ContinuousMap

namespace TopologicalSpace

section CRealcompact

/-- An ideal $M$ of $C_c(X)$ is *fixed* if there exists $x \in X$ such that $f(x) = 0$ for all
$f \in M$. -/
def IsFixedIdeal {X : Type*} [TopologicalSpace X]
    (M : Ideal (ContinuousMap.countableRangeSubring X)) : Prop :=
  ∃ x : X, ∀ f ∈ M, (f : C(X, ℝ)) x = 0

@[simp, grind =]
theorem isFixedIdeal_iff {X : Type*} [TopologicalSpace X]
    {M : Ideal (ContinuousMap.countableRangeSubring X)} :
    IsFixedIdeal M ↔ ∃ x : X, ∀ f ∈ M, (f : C(X, ℝ)) x = 0 :=
  Iff.rfl

/-- A topological space $X$ is *$c$-realcompact* (Karamzadeh--Keshtkar) if every real maximal
ideal of $C_c(X)$ is fixed. -/
def IsCRealcompact (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ M : Ideal (ContinuousMap.countableRangeSubring X), M.IsMaximal →
    Nonempty ((ContinuousMap.countableRangeSubring X ⧸ M) ≃+* ℝ) → IsFixedIdeal M

@[simp, grind =]
theorem isCRealcompact_iff {X : Type*} [TopologicalSpace X] :
    IsCRealcompact X ↔
      ∀ M : Ideal (ContinuousMap.countableRangeSubring X), M.IsMaximal →
        Nonempty ((ContinuousMap.countableRangeSubring X ⧸ M) ≃+* ℝ) → IsFixedIdeal M :=
  Iff.rfl

/-- Topological invariance of $c$-realcompactness. -/
theorem IsCRealcompact.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsCRealcompact X) (e : X ≃ₜ Y) : IsCRealcompact Y := by
  intro M hM ⟨ψ⟩
  let eMap : C(X, Y) := ⟨e, e.continuous⟩
  let eSymmMap : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  let φ : ContinuousMap.countableRangeSubring Y ≃+* ContinuousMap.countableRangeSubring X :=
    { toFun := fun g ↦ ⟨(g : C(Y, ℝ)).comp eMap, by
        refine g.property.mono ?_
        rintro _ ⟨x, rfl⟩
        exact ⟨e x, rfl⟩⟩
      invFun := fun f ↦ ⟨(f : C(X, ℝ)).comp eSymmMap, by
        refine f.property.mono ?_
        rintro _ ⟨y, rfl⟩
        exact ⟨e.symm y, rfl⟩⟩
      left_inv := fun g ↦ by ext y; simp [eMap, eSymmMap]
      right_inv := fun f ↦ by ext x; simp [eMap, eSymmMap]
      map_mul' := fun _ _ ↦ by ext x; rfl
      map_add' := fun _ _ ↦ by ext x; rfl }
  let M' : Ideal (ContinuousMap.countableRangeSubring X) := Ideal.map φ.toRingHom M
  have hM' : M'.IsMaximal := Ideal.map_isMaximal_of_equiv φ
  let qEquiv : (ContinuousMap.countableRangeSubring Y ⧸ M) ≃+*
      (ContinuousMap.countableRangeSubring X ⧸ M') :=
    Ideal.quotientEquiv M M' φ rfl
  obtain ⟨x, hx⟩ := hX M' hM' ⟨qEquiv.symm.trans ψ⟩
  refine ⟨e x, fun g hg ↦ ?_⟩
  have hmem : φ g ∈ M' := Ideal.mem_map_of_mem φ.toRingHom hg
  exact hx (φ g) hmem

/-- Positive non-vacuity witness: `ℕ` with the discrete topology is $c$-realcompact. -/
theorem isCRealcompact_nat : IsCRealcompact ℕ := by
  intro M hM ⟨ψ⟩
  have hno := (ContinuousMap.isRealMaximalIdeal_iff_not_exists_infinitelyLarge hM).mp ⟨ψ⟩
  let idNat : ContinuousMap.countableRangeSubring ℕ :=
    ⟨⟨fun n : ℕ ↦ (n : ℝ), continuous_of_discreteTopology⟩, Set.countable_range _⟩
  have hnot_inf : ¬ ContinuousMap.IsInfinitelyLargeQuotient M
      (ContinuousMap.quotientAbs M (Ideal.Quotient.mk M idNat)) :=
    fun hinf ↦ hno ⟨_, hinf⟩
  have hbdd : ∃ g ∈ M, Bornology.IsBounded ((idNat : ℕ → ℝ) '' (g : C(ℕ, ℝ)).zeroSet) := by
    by_contra hall
    push Not at hall
    exact hnot_inf ((ContinuousMap.isInfinitelyLarge_quotientAbs_iff_forall_zeroSet_unbounded hM
      idNat).mpr hall)
  obtain ⟨g, hgM, hbnd⟩ := hbdd
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp hbnd
  obtain ⟨N, hN⟩ := exists_nat_gt R
  have hsub_fin : (g : C(ℕ, ℝ)).zeroSet ⊆ ↑(Finset.range N) := by
    intro n hng
    have hball := Metric.mem_closedBall.mp (hR ⟨n, hng, rfl⟩)
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hball
    rw [Finset.mem_coe, Finset.mem_range]
    exact Nat.cast_lt.mp (lt_of_le_of_lt hball hN)
  have hfin : (g : C(ℕ, ℝ)).zeroSet.Finite := (Finset.finite_toSet _).subset hsub_fin
  by_contra hnot_fixed
  unfold IsFixedIdeal at hnot_fixed
  push Not at hnot_fixed
  choose f hfM hfx using hnot_fixed
  let s : Finset ℕ := hfin.toFinset
  let sum_f : ContinuousMap.countableRangeSubring ℕ :=
    g * g + ∑ n ∈ s, (f n * f n)
  have hsum_mem : sum_f ∈ M :=
    M.add_mem (M.mul_mem_left g hgM) (M.sum_mem fun n _ ↦ M.mul_mem_left (f n) (hfM n))
  obtain ⟨m, hm⟩ := ContinuousMap.countableRange_zeroSet_nonempty_of_mem_ideal hM.ne_top hsum_mem
  have hm_eq : ((g : C(ℕ, ℝ)) m) ^ 2 +
      ∑ n ∈ s, ((f n : C(ℕ, ℝ)) m) ^ 2 = 0 := by
    have : (sum_f : C(ℕ, ℝ)) m = 0 := hm
    simpa [sum_f, sq] using this
  have hsum_nn : 0 ≤ ∑ n ∈ s, ((f n : C(ℕ, ℝ)) m) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgm : (g : C(ℕ, ℝ)) m = 0 := by nlinarith
  have hms : m ∈ s := hfin.mem_toFinset.mpr hgm
  have hle : ((f m : C(ℕ, ℝ)) m) ^ 2 ≤ ∑ n ∈ s, ((f n : C(ℕ, ℝ)) m) ^ 2 :=
    Finset.single_le_sum (fun n _ ↦ sq_nonneg (((f n : C(ℕ, ℝ)) m))) hms
  have hfm0 : ((f m : C(ℕ, ℝ)) m) ^ 2 = 0 := by nlinarith
  exact hfx m (sq_eq_zero_iff.mp hfm0)

end CRealcompact

end TopologicalSpace
