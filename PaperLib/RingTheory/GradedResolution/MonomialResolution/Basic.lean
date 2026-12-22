module


public import TauCeti.Algebra.MvPolynomial.Division
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Minimal Monomial Generators, Cell LCMs, Simplicial Signs, and Morse Digraphs

For a multivariate polynomial ring `MvPolynomial V k` in finitely many variables `[Finite V]` over
a commutative ring `[CommRing k]` and an ideal `I : Ideal (MvPolynomial V k)`, this module builds
the combinatorial, algebraic, and discrete-Morse-theoretic foundations for monomial free resolutions
(Taylor's resolution, Batzies–Welker discrete Morse resolutions, Lyubeznik resolutions, and Scarf
complexes):

1. **Minimal monic monomial generating set `𝒢(I)` and exponent transport**:
   `MvPolynomial.minimalMonomialGenFinset`, equivalence `MvPolynomial.minimalMonomialGenEquiv` with
   Dickson's exponent basis `MvPolynomial.minimalMonomialFinset`, inverse exponent map
   `MvPolynomial.genExp`, monic-monomial divisibility (`MvPolynomial.monomial_one_dvd_iff` and
   `MvPolynomial.monomial_one_dvd_monomial_one` from upstream), pairwise non-divisibility
   `MvPolynomial.coe_dvd_coe_iff`, proper-ideal membership in `MvPolynomial.idealOfVars`, explicit
   antichain indexing `MvPolynomial.minimalMonomialGenEquivOfAntichain`, and linear-order transport
   `MvPolynomial.linearOrderOfEquiv`.
2. **Taylor cells, cell LCMs, monomial quotients, and simplicial incidence signs**:
   `MvPolynomial.TaylorCell`, `MvPolynomial.cellLcmExp`, `MvPolynomial.cellLcm`, and
   `MvPolynomial.cellLcmQuot` with universal monic-monomial LCM characterization
   `MvPolynomial.forall_mem_dvd_iff_cellLcm_dvd`, cocycle multiplication laws, and graded maximal
   ideal membership `MvPolynomial.cellLcmQuot_mem_idealOfVars`; and the descending-order simplicial
   incidence sign `MvPolynomial.cellIncidence` satisfying the codimension-two diamond identity
   `MvPolynomial.sum_cellIncidence_mul_cellIncidence_eq_zero`.
3. **Taylor face digraph `G_I`, Morse reversed digraph `G_I^A`, zig-zag decomposition, and
   acyclicity**:
   `MvPolynomial.taylorDigraph`, `MvPolynomial.morseDigraph`, matching predicates
   `MvPolynomial.IsTaylorMatching`, `MvPolynomial.IsAcyclicTaylorMatching`,
   `MvPolynomial.IsHomogeneousTaylorMatching`, and `MvPolynomial.IsHomogeneousAcyclicMatching`,
   critical cells `MvPolynomial.IsCriticalCell`, `MvPolynomial.criticalCellsOfCard`, and
   `MvPolynomial.morseRank`; low-degree criticality (`0`-cells and `1`-cells for proper ideals),
   exponent monotonicity along `TauCeti.ArrowWalk`, height invariant `MvPolynomial.morseHeight`,
   zig-zag walk decomposition to critical cells (`MvPolynomial.zigzagArrowWalkEquiv`), the zig-zag
   strict-decrease acyclicity criterion `MvPolynomial.isAcyclic_morseDigraph_of_zigzag_lt`, gradient
   path multipliers `MvPolynomial.gradientArcWeight` and `MvPolynomial.gradientPathMul`, and walk
   finiteness `MvPolynomial.finite_arrowWalk_of_isAcyclic`, together with concrete `Fin 2` over `ℚ`
   benchmark witnesses.

## Main declarations

- `MvPolynomial.minimalMonomialGenFinset`, `MvPolynomial.minimalMonomialGenEquiv`,
  `MvPolynomial.genExp`, `MvPolynomial.coe_dvd_coe_iff`,
  `MvPolynomial.minimalMonomialGenEquivOfAntichain`, `MvPolynomial.linearOrderOfEquiv`
- `MvPolynomial.TaylorCell`, `MvPolynomial.cellLcmExp`, `MvPolynomial.cellLcm`,
  `MvPolynomial.cellLcmQuot`, `MvPolynomial.forall_mem_dvd_iff_cellLcm_dvd`,
  `MvPolynomial.cellLcmQuot_mul_cellLcm`, `MvPolynomial.cellLcmQuot_mul_cellLcmQuot`,
  `MvPolynomial.cellLcmQuot_mem_idealOfVars`
- `MvPolynomial.cellIncidence`, `MvPolynomial.cellIncidence_insert_of_notMem`,
  `MvPolynomial.sum_cellIncidence_mul_cellIncidence_eq_zero`,
  `MvPolynomial.sum_powersetCard_cellIncidence_mul_cellIncidence_eq_zero`
- `MvPolynomial.taylorDigraph`, `MvPolynomial.morseDigraph`, `MvPolynomial.IsTaylorMatching`,
  `MvPolynomial.IsAcyclicTaylorMatching`, `MvPolynomial.IsHomogeneousTaylorMatching`,
  `MvPolynomial.IsHomogeneousAcyclicMatching`, `MvPolynomial.IsCriticalCell`,
  `MvPolynomial.criticalCellsOfCard`, `MvPolynomial.morseRank`
- `MvPolynomial.morseHeight`, `MvPolynomial.zigzagArrowWalkEquiv`,
  `MvPolynomial.isAcyclic_morseDigraph_of_zigzag_lt`, `MvPolynomial.gradientArcWeight`,
  `MvPolynomial.gradientPathMul`, `MvPolynomial.finite_arrowWalk_of_isAcyclic`

## References

* Trung Chau, Selvi Kara, Augustine O'Keefe, *The MorseResolutions package for Macaulay2*,
  arXiv:2307.03633 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MvPolynomial

/-! ### 1. Minimal Monomial Generating Set `𝒢(I)` and Indexing Transport -/

section LinearOrderTransport
/-- Transport a `LinearOrder` across an equivalence `e : α ≃ β` by pulling back along `e.symm`. -/
@[instance_reducible]
def linearOrderOfEquiv {α β : Type*} [LinearOrder α] (e : α ≃ β) : LinearOrder β :=
  LinearOrder.lift' e.symm e.symm.injective

/-- Definitional unfolding of `MvPolynomial.linearOrderOfEquiv`. -/
lemma linearOrderOfEquiv_def {α β : Type*} [LinearOrder α] (e : α ≃ β) :
    linearOrderOfEquiv e = LinearOrder.lift' e.symm e.symm.injective := rfl

lemma linearOrderOfEquiv_le_iff {α β : Type*} [LinearOrder α] (e : α ≃ β) {x y : β} :
    @LE.le β (linearOrderOfEquiv e).toLE x y ↔ e.symm x ≤ e.symm y := Iff.rfl

lemma linearOrderOfEquiv_lt_iff {α β : Type*} [LinearOrder α] (e : α ≃ β) {x y : β} :
    @LT.lt β (linearOrderOfEquiv e).toLT x y ↔ e.symm x < e.symm y := Iff.rfl

@[simp, grind =] lemma linearOrderOfEquiv_apply_le_iff {α β : Type*} [LinearOrder α]
    (e : α ≃ β) {a b : α} : @LE.le β (linearOrderOfEquiv e).toLE (e a) (e b) ↔ a ≤ b := by
  rw [linearOrderOfEquiv_le_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp, grind =] lemma linearOrderOfEquiv_apply_lt_iff {α β : Type*} [LinearOrder α]
    (e : α ≃ β) {a b : α} : @LT.lt β (linearOrderOfEquiv e).toLT (e a) (e b) ↔ a < b := by
  rw [linearOrderOfEquiv_lt_iff, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end LinearOrderTransport

section MinimalMonomialGenerators
variable {V k : Type*} [CommRing k] [Finite V]
/-- Finite minimal monic monomial generating set `𝒢(I)` of `I : Ideal (MvPolynomial V k)` when
`[Finite V]`, obtained as the image of `minimalMonomialFinset I` under `α ↦ monomial α 1`. -/
noncomputable def minimalMonomialGenFinset (I : Ideal (MvPolynomial V k)) :
    Finset (MvPolynomial V k) :=
  let _ := Classical.decEq (MvPolynomial V k)
  (minimalMonomialFinset I).image (fun α ↦ monomial α (1 : k))

/-- Definitional unfolding of `MvPolynomial.minimalMonomialGenFinset`. -/
lemma minimalMonomialGenFinset_def (I : Ideal (MvPolynomial V k)) :
    minimalMonomialGenFinset I = (let _ := Classical.decEq (MvPolynomial V k);
      (minimalMonomialFinset I).image (fun α ↦ monomial α (1 : k))) := rfl

@[simp] lemma coe_minimalMonomialGenFinset (I : Ideal (MvPolynomial V k)) :
    (minimalMonomialGenFinset I : Set (MvPolynomial V k)) =
      (fun α : V →₀ ℕ ↦ monomial α (1 : k)) '' minimalMonomialExponents I := by
  let _ := Classical.decEq (MvPolynomial V k)
  change (((minimalMonomialFinset I).image (fun α ↦ monomial α (1 : k)) :
    Finset (MvPolynomial V k)) : Set (MvPolynomial V k)) = _
  rw [Finset.coe_image, coe_minimalMonomialFinset]

@[simp, grind =] lemma mem_minimalMonomialGenFinset_iff {I : Ideal (MvPolynomial V k)}
    {f : MvPolynomial V k} :
    f ∈ minimalMonomialGenFinset I ↔ ∃ α ∈ minimalMonomialFinset I, monomial α (1 : k) = f := by
  let _ := Classical.decEq (MvPolynomial V k)
  change f ∈ (minimalMonomialFinset I).image (fun α ↦ monomial α (1 : k)) ↔ _
  exact Finset.mem_image

/-- Every minimal monic monomial generator of `I` belongs to `I`. -/
theorem coe_mem_ideal {I : Ideal (MvPolynomial V k)} (m : minimalMonomialGenFinset I) :
    (m : MvPolynomial V k) ∈ I := by
  obtain ⟨α, hα, hm⟩ := mem_minimalMonomialGenFinset_iff.mp m.property
  exact hm ▸ (mem_minimalMonomialFinset_iff.mp hα).prop

/-- Every monomial ideal `I` in finitely many variables is spanned by `minimalMonomialGenFinset I`.
-/
theorem IsMonomialIdeal.span_minimalMonomialGenFinset {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) :
    Ideal.span (↑(minimalMonomialGenFinset I) : Set (MvPolynomial V k)) = I := by
  rw [coe_minimalMonomialGenFinset, ← hI.eq_span_minimalMonomialExponents]

/-- For a proper ideal `I ≠ ⊤`, no minimal monomial generator of `I` equals `1`. -/
theorem coe_ne_one_of_ne_top {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    (m : minimalMonomialGenFinset I) : (m : MvPolynomial V k) ≠ 1 :=
  fun hone ↦ hItop ((Ideal.eq_top_iff_one I).mpr (hone ▸ coe_mem_ideal m))

/-- For a proper ideal `I ≠ ⊤`, every minimal monomial generator of `I` lies in the homogeneous
maximal ideal `MvPolynomial.idealOfVars V k`. -/
theorem coe_mem_idealOfVars_of_ne_top {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    (m : minimalMonomialGenFinset I) :
    (m : MvPolynomial V k) ∈ MvPolynomial.idealOfVars V k := by
  obtain ⟨α, -, hm⟩ := mem_minimalMonomialGenFinset_iff.mp m.property
  have hα0 : α ≠ 0 := fun h0 ↦ coe_ne_one_of_ne_top hItop m (by rw [← hm, h0, one_def])
  obtain ⟨v, hv⟩ : ∃ v : V, α v ≠ 0 := by by_contra! hall; exact hα0 (Finsupp.ext hall)
  rw [← hm, idealOfVars, ← Set.image_univ, mem_ideal_span_X_image]
  intro d hd; classical rw [support_monomial] at hd
  split_ifs at hd
  · simp at hd
  · rw [Finset.mem_singleton] at hd; exact ⟨v, Set.mem_univ v, hd ▸ hv⟩

section Nontrivial
variable [Nontrivial k]
/-- Over `[Nontrivial k]`, `α ↦ monomial α 1` restricts to a bijection between
`minimalMonomialFinset I` and `minimalMonomialGenFinset I`. -/
noncomputable def minimalMonomialGenEquiv (I : Ideal (MvPolynomial V k)) :
    minimalMonomialFinset I ≃ minimalMonomialGenFinset I :=
  Equiv.ofBijective
    (fun α ↦ ⟨monomial α.val
        (1 : k), mem_minimalMonomialGenFinset_iff.mpr ⟨α.val, α.property, rfl⟩⟩)
    ⟨fun _ _ h ↦ Subtype.ext ((monomial_left_injective one_ne_zero) (congrArg Subtype.val h)),
      fun m ↦ let ⟨α, hα, hm⟩ := mem_minimalMonomialGenFinset_iff.mp m.property
        ⟨⟨α, hα⟩, Subtype.ext hm⟩⟩

/-- Definitional unfolding of `MvPolynomial.minimalMonomialGenEquiv`. -/
lemma minimalMonomialGenEquiv_def (I : Ideal (MvPolynomial V k)) :
    minimalMonomialGenEquiv I = Equiv.ofBijective
      (fun α ↦ ⟨monomial α.val
          (1 : k), mem_minimalMonomialGenFinset_iff.mpr ⟨α.val, α.property, rfl⟩⟩)
      ⟨fun _ _ h ↦ Subtype.ext ((monomial_left_injective one_ne_zero) (congrArg Subtype.val h)),
        fun m ↦ let ⟨α, hα, hm⟩ := mem_minimalMonomialGenFinset_iff.mp m.property
          ⟨⟨α, hα⟩, Subtype.ext hm⟩⟩ := rfl

@[simp, grind =] theorem coe_minimalMonomialGenEquiv (I : Ideal (MvPolynomial V k))
    (α : minimalMonomialFinset I) :
    (minimalMonomialGenEquiv I α : MvPolynomial V k) = monomial α.val (1 : k) := rfl

@[simp, grind =] theorem monomial_minimalMonomialGenEquiv_symm (I : Ideal (MvPolynomial V k))
    (m : minimalMonomialGenFinset I) :
    monomial ((minimalMonomialGenEquiv I).symm m).val (1 : k) = (m : MvPolynomial V k) := by
  simpa only [coe_minimalMonomialGenEquiv] using
    congrArg Subtype.val ((minimalMonomialGenEquiv I).apply_symm_apply m)

/-- Exponent tuple `α : V →₀ ℕ` of a minimal monic monomial generator `m ∈ 𝒢(I)` over
`[Nontrivial k]`. -/
noncomputable def genExp {I : Ideal (MvPolynomial V k)} (m : minimalMonomialGenFinset I) :
    V →₀ ℕ := ((minimalMonomialGenEquiv I).symm m).val

/-- Definitional unfolding of `MvPolynomial.genExp`. -/
lemma genExp_def {I : Ideal (MvPolynomial V k)} (m : minimalMonomialGenFinset I) :
    genExp m = ((minimalMonomialGenEquiv I).symm m).val := rfl

@[simp, grind =] theorem monomial_genExp {I : Ideal (MvPolynomial V k)}
    (m : minimalMonomialGenFinset I) :
    monomial (genExp m) (1 : k) = (m : MvPolynomial V k) :=
  monomial_minimalMonomialGenEquiv_symm I m

@[simp, grind =] theorem genExp_minimalMonomialGenEquiv {I : Ideal (MvPolynomial V k)}
    (α : minimalMonomialFinset I) : genExp (minimalMonomialGenEquiv I α) = α.val := by
  rw [genExp_def, Equiv.symm_apply_apply]

/-- Over `[Nontrivial k]`, `genExp` is injective on `minimalMonomialGenFinset I`. -/
theorem genExp_injective {I : Ideal (MvPolynomial V k)} : Function.Injective (genExp (I := I)) :=
  fun _ _ h ↦ (minimalMonomialGenEquiv I).symm.injective (Subtype.ext h)

@[simp, grind =] theorem genExp_inj {I : Ideal (MvPolynomial V k)}
    {m₁ m₂ : minimalMonomialGenFinset I} : genExp m₁ = genExp m₂ ↔ m₁ = m₂ :=
  genExp_injective.eq_iff

/-- Every `genExp m` belongs to `minimalMonomialFinset I`. -/
theorem genExp_mem_minimalMonomialFinset {I : Ideal (MvPolynomial V k)}
    (m : minimalMonomialGenFinset I) : genExp m ∈ minimalMonomialFinset I :=
  ((minimalMonomialGenEquiv I).symm m).property

/-- Every `genExp m` belongs to `minimalMonomialExponents I`. -/
theorem genExp_mem_minimalMonomialExponents {I : Ideal (MvPolynomial V k)}
    (m : minimalMonomialGenFinset I) : genExp m ∈ minimalMonomialExponents I :=
  mem_minimalMonomialFinset_iff.mp (genExp_mem_minimalMonomialFinset m)

@[simp, grind =] theorem card_minimalMonomialGenFinset (I : Ideal (MvPolynomial V k)) :
    (minimalMonomialGenFinset I).card = (minimalMonomialFinset I).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (minimalMonomialGenEquiv I).symm

@[simp, grind =] theorem genExp_le_genExp_iff {I : Ideal (MvPolynomial V k)}
    {m₁ m₂ : minimalMonomialGenFinset I} : genExp m₁ ≤ genExp m₂ ↔ m₁ = m₂ := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩; by_contra hne
  exact isAntichain_minimalMonomialExponents I (genExp_mem_minimalMonomialExponents m₁)
    (genExp_mem_minimalMonomialExponents m₂) (genExp_injective.ne hne) hle

/-- **Antichain non-divisibility on `𝒢(I)`.** Among minimal monic monomial generators of `I`,
one divides another if and only if they are equal. -/
@[simp, grind =] theorem coe_dvd_coe_iff {I : Ideal (MvPolynomial V k)}
    {m₁ m₂ : minimalMonomialGenFinset I} :
    (m₁ : MvPolynomial V k) ∣ (m₂ : MvPolynomial V k) ↔ m₁ = m₂ := by
  rw [← monomial_genExp m₁, ← monomial_genExp m₂, monomial_one_dvd_monomial_one,
    genExp_le_genExp_iff]

/-- For a proper ideal `I ≠ ⊤` over `[Nontrivial k]`, every minimal generator has nonzero
exponent tuple. -/
theorem genExp_ne_zero_of_ne_top {I : Ideal (MvPolynomial V k)} (hItop : I ≠ ⊤)
    (m : minimalMonomialGenFinset I) : genExp m ≠ 0 :=
  fun h0 ↦ coe_ne_one_of_ne_top hItop m (by rw [← monomial_genExp m, h0, one_def])

/-- Explicit equivalence `ι ≃ minimalMonomialGenFinset I` built from an injective coordinatewise
antichain `B : ι → (V →₀ ℕ)` whose monic monomials span `I`. -/
noncomputable def minimalMonomialGenEquivOfAntichain {ι : Type*}
    {I : Ideal (MvPolynomial V k)} {B : ι → V →₀ ℕ}
    (hB_inj : Function.Injective B) (hB_anti : Pairwise fun i j ↦ ¬ B i ≤ B j)
    (hI : I = Ideal.span (Set.range fun i ↦ monomial (B i) (1 : k))) :
    ι ≃ minimalMonomialGenFinset I := by
  have hspan_img : I = Ideal.span ((fun β : V →₀ ℕ ↦ monomial β (1 : k)) '' Set.range B) := by
    rw [← Set.range_comp]; exact hI
  have hmon : IsMonomialIdeal I := hspan_img ▸ isMonomialIdeal_span_monomial_image (Set.range B)
  have hanti_set : IsAntichain (· ≤ ·) (Set.range B) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne; exact hB_anti (fun hij ↦ hne (congrArg B hij))
  have hrange_eq : Set.range B = minimalMonomialExponents I :=
    hmon.eq_minimalMonomialExponents_iff.mpr ⟨hanti_set, hspan_img⟩
  exact Equiv.ofBijective
    (fun i ↦ ⟨monomial (B i) (1 : k), mem_minimalMonomialGenFinset_iff.mpr
      ⟨B i, mem_minimalMonomialFinset_iff.mpr (hrange_eq ▸ Set.mem_range_self i), rfl⟩⟩)
    ⟨fun _ _ h ↦ hB_inj ((monomial_left_injective one_ne_zero) (congrArg Subtype.val h)),
      fun m ↦ by
        obtain ⟨i, hi⟩ : genExp m ∈ Set.range B :=
          hrange_eq.symm ▸ genExp_mem_minimalMonomialExponents m
        exact ⟨i, Subtype.ext (by dsimp only; rw [hi, monomial_genExp])⟩⟩

@[simp, grind =] theorem coe_minimalMonomialGenEquivOfAntichain {ι : Type*}
    {I : Ideal (MvPolynomial V k)} {B : ι → V →₀ ℕ}
    (hB_inj : Function.Injective B) (hB_anti : Pairwise fun i j ↦ ¬ B i ≤ B j)
    (hI : I = Ideal.span (Set.range fun i ↦ monomial (B i) (1 : k))) (i : ι) :
    (minimalMonomialGenEquivOfAntichain hB_inj hB_anti hI i : MvPolynomial V k) =
      monomial (B i) (1 : k) := rfl

@[simp, grind =] theorem genExp_minimalMonomialGenEquivOfAntichain {ι : Type*}
    {I : Ideal (MvPolynomial V k)} {B : ι → V →₀ ℕ}
    (hB_inj : Function.Injective B) (hB_anti : Pairwise fun i j ↦ ¬ B i ≤ B j)
    (hI : I = Ideal.span (Set.range fun i ↦ monomial (B i) (1 : k))) (i : ι) :
    genExp (minimalMonomialGenEquivOfAntichain hB_inj hB_anti hI i) = B i :=
  (monomial_left_injective one_ne_zero) (by
    dsimp only; rw [monomial_genExp, coe_minimalMonomialGenEquivOfAntichain])
end Nontrivial
end MinimalMonomialGenerators

/-! ### 2. Cell LCM, Monomial Quotients, and Simplicial Incidence Signs -/

section CellLcmAndIncidence
variable {V k : Type*} [CommRing k] [Finite V]
/-- A Taylor cell of `I` is a finite subset `σ ⊆ 𝒢(I)` of minimal monic monomial generators. -/
abbrev TaylorCell (I : Ideal (MvPolynomial V k)) : Type _ := Finset (minimalMonomialGenFinset I)

section CellLcm
variable [Nontrivial k] {I : Ideal (MvPolynomial V k)}
/-- Exponent `σ.sup genExp : V →₀ ℕ` of the least common multiple of a Taylor cell `σ`. -/
noncomputable def cellLcmExp (σ : TaylorCell I) : V →₀ ℕ := σ.sup genExp

/-- Definitional unfolding of `MvPolynomial.cellLcmExp`. -/
lemma cellLcmExp_def (σ : TaylorCell I) : cellLcmExp σ = σ.sup genExp := rfl

/-- Least common multiple monic monomial `m_σ = monomial (cellLcmExp σ) 1` of a Taylor cell `σ`. -/
noncomputable def cellLcm (σ : TaylorCell I) : MvPolynomial V k := monomial (cellLcmExp σ) (1 : k)

/-- Definitional unfolding of `MvPolynomial.cellLcm`. -/
lemma cellLcm_def (σ : TaylorCell I) : cellLcm σ = monomial (cellLcmExp σ) (1 : k) := rfl

/-- Monomial quotient `m_σ / m_τ = monomial (cellLcmExp σ - cellLcmExp τ) 1` for Taylor cells
`σ, τ` (multiplicative whenever `cellLcmExp τ ≤ cellLcmExp σ`). -/
noncomputable def cellLcmQuot (σ τ : TaylorCell I) : MvPolynomial V k :=
  monomial (cellLcmExp σ - cellLcmExp τ) (1 : k)

/-- Definitional unfolding of `MvPolynomial.cellLcmQuot`. -/
lemma cellLcmQuot_def (σ τ : TaylorCell I) :
    cellLcmQuot σ τ = monomial (cellLcmExp σ - cellLcmExp τ) (1 : k) := rfl

@[simp, grind =] theorem cellLcmExp_empty : cellLcmExp (∅ : TaylorCell I) = 0 := Finset.sup_empty

@[simp, grind =] theorem cellLcm_empty : cellLcm (∅ : TaylorCell I) = 1 := by
  rw [cellLcm_def, cellLcmExp_empty, one_def]

@[simp, grind =] theorem cellLcmExp_singleton (m : minimalMonomialGenFinset I) :
    cellLcmExp ({m} : TaylorCell I) = genExp m := Finset.sup_singleton

@[simp, grind =] theorem cellLcm_singleton (m : minimalMonomialGenFinset I) :
    cellLcm ({m} : TaylorCell I) = (m : MvPolynomial V k) := by
  rw [cellLcm_def, cellLcmExp_singleton, monomial_genExp]

@[simp, grind =] theorem cellLcmExp_insert [DecidableEq (minimalMonomialGenFinset I)]
    (m : minimalMonomialGenFinset I) (σ : TaylorCell I) :
    cellLcmExp (insert m σ) = genExp m ⊔ cellLcmExp σ := Finset.sup_insert

@[simp, grind =] theorem cellLcmExp_union [DecidableEq (minimalMonomialGenFinset I)]
    (σ τ : TaylorCell I) : cellLcmExp (σ ∪ τ) = cellLcmExp σ ⊔ cellLcmExp τ := Finset.sup_union

/-- Inclusion of Taylor cells induces coordinatewise dominance of LCM exponents. -/
theorem cellLcmExp_mono {σ τ : TaylorCell I} (h : τ ⊆ σ) : cellLcmExp τ ≤ cellLcmExp σ :=
  Finset.sup_mono h

@[simp, grind =] theorem cellLcm_dvd_cellLcm_iff {σ τ : TaylorCell I} :
    cellLcm τ ∣ cellLcm σ ↔ cellLcmExp τ ≤ cellLcmExp σ := by
  rw [cellLcm_def, cellLcm_def, monomial_one_dvd_monomial_one]

@[simp, grind =] theorem coe_dvd_cellLcm_iff {m : minimalMonomialGenFinset I}
    {σ : TaylorCell I} : (m : MvPolynomial V k) ∣ cellLcm σ ↔ genExp m ≤ cellLcmExp σ := by
  rw [← monomial_genExp m, cellLcm_def, monomial_one_dvd_monomial_one]

/-- Every generator `m ∈ σ` divides `cellLcm σ`. -/
theorem coe_dvd_cellLcm_of_mem {m : minimalMonomialGenFinset I} {σ : TaylorCell I} (hm : m ∈ σ) :
    (m : MvPolynomial V k) ∣ cellLcm σ := coe_dvd_cellLcm_iff.mpr (Finset.le_sup hm)

/-- **Universal monic-monomial LCM property.** Over `[Nontrivial k]`, every generator `m ∈ σ`
divides `f : MvPolynomial V k` if and only if `cellLcm σ` divides `f`. -/
theorem forall_mem_dvd_iff_cellLcm_dvd {σ : TaylorCell I} {f : MvPolynomial V k} :
    (∀ m ∈ σ, (m : MvPolynomial V k) ∣ f) ↔ cellLcm σ ∣ f := by
  simp_rw [← monomial_genExp, cellLcm_def, monomial_one_dvd_iff, cellLcmExp_def, Finset.sup_le_iff]
  exact ⟨fun h β hβ m hm ↦ h m hm β hβ, fun h m hm β hβ ↦ h β hβ m hm⟩

@[simp, grind =] theorem cellLcm_eq_cellLcm_iff {σ τ : TaylorCell I} :
    cellLcm σ = cellLcm τ ↔ cellLcmExp σ = cellLcmExp τ := by
  rw [cellLcm_def, cellLcm_def, (monomial_left_injective one_ne_zero).eq_iff]

@[simp] theorem cellLcm_ne_zero (σ : TaylorCell I) : cellLcm σ ≠ 0 := by
  intro h; classical
  have hc := congrArg (fun p : MvPolynomial V k ↦ p.coeff (cellLcmExp σ)) h
  rw [cellLcm_def, coeff_monomial, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero,
    zero_apply] at hc
  exact one_ne_zero hc

/-- For any nonempty Taylor cell `σ`, `cellLcm σ` belongs to `I`. -/
theorem cellLcm_mem_ideal_of_nonempty {σ : TaylorCell I} (hσ : σ.Nonempty) : cellLcm σ ∈ I := by
  obtain ⟨m, hm⟩ := hσ; obtain ⟨q, hq⟩ := coe_dvd_cellLcm_of_mem hm
  exact hq ▸ I.mul_mem_right q (coe_mem_ideal m)

@[simp, grind =] theorem cellLcmQuot_self (σ : TaylorCell I) : cellLcmQuot σ σ = 1 := by
  rw [cellLcmQuot_def, tsub_self, one_def]

@[simp, grind =] theorem cellLcmQuot_empty_right (σ : TaylorCell I) :
    cellLcmQuot σ ∅ = cellLcm σ := by rw [cellLcmQuot_def, cellLcmExp_empty, tsub_zero, cellLcm_def]

/-- When `cellLcmExp τ ≤ cellLcmExp σ`, `cellLcmQuot σ τ * cellLcm τ = cellLcm σ`. -/
theorem cellLcmQuot_mul_cellLcm {σ τ : TaylorCell I} (h : cellLcmExp τ ≤ cellLcmExp σ) :
    cellLcmQuot σ τ * cellLcm τ = cellLcm σ := by
  rw [cellLcmQuot_def, cellLcm_def, cellLcm_def, monomial_mul_monomial, mul_one,
    tsub_add_cancel_of_le h]

/-- Cocycle identity `cellLcmQuot σ τ * cellLcmQuot τ ρ = cellLcmQuot σ ρ` along nested LCM
exponents `cellLcmExp ρ ≤ cellLcmExp τ ≤ cellLcmExp σ`. -/
theorem cellLcmQuot_mul_cellLcmQuot {σ τ ρ : TaylorCell I}
    (h₁ : cellLcmExp ρ ≤ cellLcmExp τ) (h₂ : cellLcmExp τ ≤ cellLcmExp σ) :
    cellLcmQuot σ τ * cellLcmQuot τ ρ = cellLcmQuot σ ρ := by
  rw [cellLcmQuot_def, cellLcmQuot_def, cellLcmQuot_def, monomial_mul_monomial, mul_one]
  refine congrArg (fun γ ↦ monomial γ (1 : k)) (Finsupp.ext fun v ↦ ?_)
  have hv₁ := h₁ v; have hv₂ := h₂ v
  simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]; omega

/-- When `cellLcmExp τ ≤ cellLcmExp σ` and `cellLcm σ ≠ cellLcm τ`, the monomial quotient
`cellLcmQuot σ τ` has positive degree and therefore lies in `MvPolynomial.idealOfVars V k`. -/
theorem cellLcmQuot_mem_idealOfVars {σ τ : TaylorCell I}
    (h : cellLcmExp τ ≤ cellLcmExp σ) (hne : cellLcm σ ≠ cellLcm τ) :
    cellLcmQuot σ τ ∈ MvPolynomial.idealOfVars V k := by
  have hexp_ne : cellLcmExp σ ≠ cellLcmExp τ := mt cellLcm_eq_cellLcm_iff.mpr hne
  obtain ⟨v, hv⟩ : ∃ v : V, (cellLcmExp σ - cellLcmExp τ) v ≠ 0 := by
    by_contra! hall
    refine hexp_ne (Finsupp.ext fun v ↦ ?_)
    have hle := h v; have hsub := hall v; rw [Finsupp.tsub_apply] at hsub; omega
  rw [cellLcmQuot_def, idealOfVars, ← Set.image_univ, mem_ideal_span_X_image]
  intro d hd; classical
  rw [support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hd
  exact ⟨v, Set.mem_univ v, hd ▸ hv⟩
end CellLcm

section SimplicialIncidence
variable {I : Ideal (MvPolynomial V k)}
/-- Ordered simplicial incidence sign `[σ : σ'] ∈ {-1, 0, 1}` of Taylor cells with respect to a
linear order `ord` on `minimalMonomialGenFinset I`, viewing each cell `σ` in descending order
`m₁ > ⋯ > m_r` so that deleting `m ∈ σ \ σ'` introduces `(-1)` raised to the number of elements in
`σ'` strictly greater than `m` under `ord`. -/
noncomputable def cellIncidence (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ σ' : TaylorCell I) : ℤ := by
  classical
  exact if σ' ⊆ σ ∧ σ'.card + 1 = σ.card then
    ∑ m ∈ σ \ σ',
      (-1 : ℤ) ^ (@Finset.filter _ (fun x ↦ @LT.lt _ ord.toLT m x) (ord.toDecidableLT m) σ').card
  else 0

/-- Definitional unfolding of `MvPolynomial.cellIncidence`. -/
lemma cellIncidence_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (σ σ' : TaylorCell I) :
    cellIncidence ord σ σ' =
      (by classical exact if σ' ⊆ σ ∧ σ'.card + 1 = σ.card then
        ∑ m ∈ σ \ σ', (-1 : ℤ) ^
          (@Finset.filter _ (fun x ↦ @LT.lt _ ord.toLT m x) (ord.toDecidableLT m) σ').card
      else 0) := rfl

/-- When `σ'` is not a codimension-one face of `σ`, `cellIncidence ord σ σ' = 0`. -/
theorem cellIncidence_of_not_adj (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ σ' : TaylorCell I} (h : ¬ (σ' ⊆ σ ∧ σ'.card + 1 = σ.card)) :
    cellIncidence ord σ σ' = 0 := by rw [cellIncidence_def]; exact ite_eq_right h

/-- Explicit formula for `cellIncidence ord (insert m σ') σ'` when `m ∉ σ'`. -/
theorem cellIncidence_insert_of_notMem [DecidableEq (minimalMonomialGenFinset I)]
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {m : minimalMonomialGenFinset I} {σ' : TaylorCell I} (hm : m ∉ σ') :
    cellIncidence ord (insert m σ') σ' =
      (-1 : ℤ) ^
        (@Finset.filter _ (fun x ↦ @LT.lt _ ord.toLT m x) (ord.toDecidableLT m) σ').card := by
  have hadj : σ' ⊆ insert m σ' ∧ σ'.card + 1 = (insert m σ').card :=
    ⟨Finset.subset_insert m σ', (Finset.card_insert_of_notMem hm).symm⟩
  rw [cellIncidence_def, ite_eq_left hadj]
  refine Finset.sum_eq_single m (fun b hb hbm ↦ False.elim ?_) (fun hnot ↦ False.elim (hnot ?_))
  · simp only [Finset.mem_sdiff, Finset.mem_insert] at hb
    exact hb.2 (hb.1.resolve_left hbm)
  · simp only [Finset.mem_sdiff, Finset.mem_insert]
    exact ⟨Or.inl trivial, hm⟩

@[simp, grind =] theorem cellIncidence_singleton_empty
    (ord : LinearOrder (minimalMonomialGenFinset I)) (m : minimalMonomialGenFinset I) :
    cellIncidence ord {m} ∅ = 1 := by
  classical simpa using cellIncidence_insert_of_notMem ord (Finset.notMem_empty m)

/-- Whenever `σ'` is a codimension-one face of `σ`, `(cellIncidence ord σ σ')² = 1`. -/
theorem cellIncidence_mul_self (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ σ' : TaylorCell I} (hsub : σ' ⊆ σ) (hcard : σ'.card + 1 = σ.card) :
    cellIncidence ord σ σ' * cellIncidence ord σ σ' = 1 := by
  classical
  have hsd_card : (σ \ σ').card = 1 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hsd_card
  have hm_not : m ∉ σ' := (Finset.mem_sdiff.mp (hm ▸ Finset.mem_singleton_self m)).2
  have hins : insert m σ' = σ := by
    rw [← Finset.union_sdiff_of_subset hsub, hm, Finset.union_comm, Finset.singleton_union]
  rw [← hins, cellIncidence_insert_of_notMem ord hm_not, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow]

/-- Whenever `σ'` is a codimension-one face of `σ`, `cellIncidence ord σ σ'` is a unit in `ℤ`. -/
theorem isUnit_cellIncidence (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ σ' : TaylorCell I} (hsub : σ' ⊆ σ) (hcard : σ'.card + 1 = σ.card) :
    IsUnit (cellIncidence ord σ σ') :=
  isUnit_iff_exists_inv.mpr ⟨_, cellIncidence_mul_self ord hsub hcard⟩

private lemma sum_univ_cellIncidence_mul_eq_zero_aux
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ τ : TaylorCell I} (hsub : τ ⊆ σ) (hcard : τ.card + 2 = σ.card) :
    ∑ σ' : TaylorCell I, cellIncidence ord σ σ' * cellIncidence ord σ' τ = 0 := by
  let _ := ord
  have hsd_card : (σ \ τ).card = 2 := by rw [Finset.card_sdiff_of_subset hsub]; omega
  obtain ⟨x, y, hxy, hsd⟩ := Finset.card_eq_two.mp hsd_card
  suffices key : ∀ a b : minimalMonomialGenFinset I, a < b → σ \ τ = {a, b} →
      ∑ σ' : TaylorCell I, cellIncidence ord σ σ' * cellIncidence ord σ' τ = 0 by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    exacts [key x y hlt hsd, key y x hgt (Finset.pair_comm x y ▸ hsd)]
  intro a b hab hsdiff
  have haτ : a ∉ τ := (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_insert_self a {b})).2
  have hbτ : b ∉ τ :=
    (Finset.mem_sdiff.mp (hsdiff ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
  have hσ_eq : σ = insert a (insert b τ) := by
    rw [← Finset.union_sdiff_of_subset hsub, hsdiff]; ext z; simp
  have hab_ne : a ≠ b := ne_of_lt hab
  have hins_ne : (insert a τ : TaylorCell I) ≠ insert b τ := fun h ↦ by
    rcases Finset.mem_insert.mp (h ▸ Finset.mem_insert_self a τ) with rfl | ha''
    exacts [hab_ne rfl, haτ ha'']
  have hvanish : ∀ σ' : TaylorCell I, σ' ∉ ({insert a τ, insert b τ} : Finset (TaylorCell I)) →
      cellIncidence ord σ σ' * cellIncidence ord σ' τ = 0 := by
    intro σ' hnot; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_cases h₁ : σ' ⊆ σ ∧ σ'.card + 1 = σ.card
    · by_cases h₂ : τ ⊆ σ' ∧ τ.card + 1 = σ'.card
      · have hsd₁ : (σ' \ τ).card = 1 := by rw [Finset.card_sdiff_of_subset h₂.1]; omega
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hsd₁
        have hc_in : c ∈ σ \ τ := Finset.sdiff_subset_sdiff h₁.1 (Finset.Subset.refl _)
          (hc ▸ Finset.mem_singleton_self c)
        have hσ'_eq : σ' = insert c τ := by
          rw [← Finset.union_sdiff_of_subset h₂.1, hc, Finset.union_comm, Finset.singleton_union]
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hc_in
        rcases hc_in with rfl | rfl
        exacts [False.elim (hnot.1 hσ'_eq), False.elim (hnot.2 hσ'_eq)]
      · rw [cellIncidence_of_not_adj ord h₂, mul_zero]
    · rw [cellIncidence_of_not_adj ord h₁, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun σ' _ hnot ↦ hvanish σ' hnot),
    Finset.sum_pair hins_ne]
  have hb_not_ins_a : b ∉ insert a τ := by
    rw [Finset.mem_insert, not_or]; exact ⟨hab_ne.symm, hbτ⟩
  have ha_not_ins_b : a ∉ insert b τ := by
    rw [Finset.mem_insert, not_or]; exact ⟨hab_ne, haτ⟩
  have h1 : cellIncidence ord σ (insert a τ) = (-1 : ℤ) ^ (τ.filter fun z ↦ b < z).card := by
    conv_lhs => rw [hσ_eq, Finset.insert_comm]
    rw [cellIncidence_insert_of_notMem ord hb_not_ins_a, Finset.filter_insert,
      ite_eq_right (not_lt_of_gt hab)]
  have h2 : cellIncidence ord (insert a τ) τ = (-1 : ℤ) ^ (τ.filter fun z ↦ a < z).card :=
    cellIncidence_insert_of_notMem ord haτ
  have h3 : cellIncidence ord σ (insert b τ) = (-1 : ℤ) ^ ((τ.filter fun z ↦ a < z).card + 1) := by
    conv_lhs => rw [hσ_eq]
    rw [cellIncidence_insert_of_notMem ord ha_not_ins_b, Finset.filter_insert, ite_eq_left hab,
      Finset.card_insert_of_notMem (by simp [hbτ])]
  have h4 : cellIncidence ord (insert b τ) τ = (-1 : ℤ) ^ (τ.filter fun z ↦ b < z).card :=
    cellIncidence_insert_of_notMem ord hbτ
  rw [h1, h2, h3, h4, pow_succ]; ring

/-- **Simplicial diamond sign identity (`Finset.univ` filter form).** For `τ ⊆ σ` with
`τ.card + 2 = σ.card`, the signed incidence products `[σ : σ'] [σ' : τ]` over all codimension-one
faces `σ'` of `σ` sum to zero. -/
theorem sum_cellIncidence_mul_cellIncidence_eq_zero
    (ord : LinearOrder (minimalMonomialGenFinset I)) {σ τ : TaylorCell I}
    [DecidablePred fun s : TaylorCell I ↦ s ⊆ σ ∧ s.card + 1 = σ.card]
    (hsub : τ ⊆ σ) (hcard : τ.card + 2 = σ.card) :
    ∑ σ' ∈ (Finset.univ : Finset (TaylorCell I)).filter (fun s ↦ s ⊆ σ ∧ s.card + 1 = σ.card),
      cellIncidence ord σ σ' * cellIncidence ord σ' τ = 0 := by
  rw [← sum_univ_cellIncidence_mul_eq_zero_aux ord hsub hcard]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun σ' _ hnot ↦ ?_
  rw [Finset.mem_filter] at hnot
  rw [cellIncidence_of_not_adj ord (fun h ↦ hnot ⟨Finset.mem_univ σ', h⟩), zero_mul]

/-- **Simplicial diamond sign identity (`powersetCard` form).** For `τ ⊆ σ` with
`τ.card + 2 = σ.card`, summing `[σ : σ'] [σ' : τ]` over `σ.powersetCard (σ.card - 1)` yields `0`.
-/
theorem sum_powersetCard_cellIncidence_mul_cellIncidence_eq_zero
    (ord : LinearOrder (minimalMonomialGenFinset I))
    {σ τ : TaylorCell I} (hsub : τ ⊆ σ) (hcard : τ.card + 2 = σ.card) :
    ∑ σ' ∈ σ.powersetCard (σ.card - 1),
      cellIncidence ord σ σ' * cellIncidence ord σ' τ = 0 := by
  rw [← sum_univ_cellIncidence_mul_eq_zero_aux ord hsub hcard]
  refine Finset.sum_subset (Finset.subset_univ _) fun σ' _ hnot ↦ ?_
  rw [Finset.mem_powersetCard] at hnot
  rw [cellIncidence_of_not_adj ord (fun ⟨hs, hc⟩ ↦ hnot ⟨hs, by omega⟩), zero_mul]
end SimplicialIncidence
end CellLcmAndIncidence

/-! ### 3. Taylor Face Digraph, Morse Reversed Digraph, Matchings, and Gradient Paths -/

section MorseTheory
variable {V k : Type*} [CommRing k] [Finite V]
/-- The Taylor face digraph `G_I` on `TaylorCell I`, with a directed arc `σ → σ'` precisely when
`σ' ⊆ σ` and `σ'.card + 1 = σ.card`. -/
def taylorDigraph (I : Ideal (MvPolynomial V k)) : Digraph (TaylorCell I) where
  Adj σ σ' := σ' ⊆ σ ∧ σ'.card + 1 = σ.card

/-- Definitional unfolding of `MvPolynomial.taylorDigraph`. -/
lemma taylorDigraph_def (I : Ideal (MvPolynomial V k)) :
    taylorDigraph I = ⟨fun σ σ' ↦ σ' ⊆ σ ∧ σ'.card + 1 = σ.card⟩ := rfl

@[simp, grind =] theorem taylorDigraph_adj (I : Ideal (MvPolynomial V k)) (σ σ' : TaylorCell I) :
    (taylorDigraph I).Adj σ σ' ↔ σ' ⊆ σ ∧ σ'.card + 1 = σ.card := .rfl

/-- Inserting `m ∉ σ'` produces an arc `insert m σ' → σ'` in `taylorDigraph I`. -/
theorem taylorDigraph_adj_insert_of_notMem {I : Ideal (MvPolynomial V k)}
    [DecidableEq (minimalMonomialGenFinset I)]
    {m : minimalMonomialGenFinset I} {σ' : TaylorCell I} (hm : m ∉ σ') :
    (taylorDigraph I).Adj (insert m σ') σ' :=
  ⟨Finset.subset_insert m σ', (Finset.card_insert_of_notMem hm).symm⟩

/-- The Taylor face digraph `taylorDigraph I` is acyclic since cardinality strictly decreases along
every directed arc. -/
theorem isAcyclic_taylorDigraph (I : Ideal (MvPolynomial V k)) :
    (taylorDigraph I).IsAcyclic := by
  have hlt : ∀ {u v : TaylorCell I}, Relation.TransGen (taylorDigraph I).Adj u v →
      v.card < u.card := by
    intro u v h; induction h with
    | single hadj => have hc := hadj.2; omega
    | tail _ hadj ih => have hc := hadj.2; omega
  exact fun v hv ↦ lt_irrefl v.card (hlt hv)

/-- The discrete Morse digraph `G_I^A` obtained from `taylorDigraph I` by reversing all pairs in
`A ⊆ TaylorCell I × TaylorCell I`. -/
def morseDigraph (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) : Digraph (TaylorCell I) where
  Adj u v := ((taylorDigraph I).Adj u v ∧ (u, v) ∉ A) ∨ (v, u) ∈ A

/-- Definitional unfolding of `MvPolynomial.morseDigraph`. -/
lemma morseDigraph_def (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) :
    morseDigraph I A = ⟨fun u v ↦ ((taylorDigraph I).Adj u v ∧ (u, v) ∉ A) ∨ (v, u) ∈ A⟩ := rfl

@[simp, grind =] theorem morseDigraph_adj (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (u v : TaylorCell I) :
    (morseDigraph I A).Adj u v ↔ ((taylorDigraph I).Adj u v ∧ (u, v) ∉ A) ∨ (v, u) ∈ A := .rfl

@[simp, grind =] theorem morseDigraph_empty (I : Ideal (MvPolynomial V k)) :
    morseDigraph I ∅ = taylorDigraph I := by ext u v; simp

/-- `A` is a Taylor matching for `I` if every pair in `A` is a directed arc of `taylorDigraph I`
and distinct pairs in `A` have pairwise disjoint endpoints. -/
def IsTaylorMatching (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) : Prop :=
  (∀ e ∈ A, (taylorDigraph I).Adj e.1 e.2) ∧
    ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2

/-- Definitional unfolding of `MvPolynomial.IsTaylorMatching`. -/
lemma isTaylorMatching_def (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) :
    IsTaylorMatching I A = ((∀ e ∈ A, (taylorDigraph I).Adj e.1 e.2) ∧
      ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) := rfl

@[grind =] theorem isTaylorMatching_iff {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} :
    IsTaylorMatching I A ↔ (∀ e ∈ A, (taylorDigraph I).Adj e.1 e.2) ∧
      ∀ e₁ ∈ A, ∀ e₂ ∈ A, e₁ ≠ e₂ → e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := .rfl

/-- `A` is an acyclic Taylor matching if `A` is a Taylor matching and `morseDigraph I A` is
directed-acyclic. -/
def IsAcyclicTaylorMatching (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) : Prop :=
  IsTaylorMatching I A ∧ (morseDigraph I A).IsAcyclic

/-- Definitional unfolding of `MvPolynomial.IsAcyclicTaylorMatching`. -/
lemma isAcyclicTaylorMatching_def (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) :
    IsAcyclicTaylorMatching I A = (IsTaylorMatching I A ∧ (morseDigraph I A).IsAcyclic) := rfl

@[grind =] theorem isAcyclicTaylorMatching_iff {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} :
    IsAcyclicTaylorMatching I A ↔ IsTaylorMatching I A ∧ (morseDigraph I A).IsAcyclic := .rfl

/-- Over `[Nontrivial k]`, `A` is a homogeneous Taylor matching if `A` is a Taylor matching and
every matched pair `(σ, σ') ∈ A` preserves `cellLcm`. -/
def IsHomogeneousTaylorMatching [Nontrivial k] (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) : Prop :=
  IsTaylorMatching I A ∧ ∀ e ∈ A, cellLcm e.1 = cellLcm e.2

/-- Definitional unfolding of `MvPolynomial.IsHomogeneousTaylorMatching`. -/
lemma isHomogeneousTaylorMatching_def [Nontrivial k] (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) :
    IsHomogeneousTaylorMatching I A =
      (IsTaylorMatching I A ∧ ∀ e ∈ A, cellLcm e.1 = cellLcm e.2) := rfl

@[grind =] theorem isHomogeneousTaylorMatching_iff [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} :
    IsHomogeneousTaylorMatching I A ↔
      IsTaylorMatching I A ∧ ∀ e ∈ A, cellLcm e.1 = cellLcm e.2 := .rfl

/-- Over `[Nontrivial k]`, `A` is a homogeneous acyclic Taylor matching (Batzies–Welker Morse
matching) if `A` is a Taylor matching, `morseDigraph I A` is acyclic, and `A` preserves `cellLcm`.
-/
def IsHomogeneousAcyclicMatching [Nontrivial k] (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) : Prop :=
  IsTaylorMatching I A ∧ (morseDigraph I A).IsAcyclic ∧ ∀ e ∈ A, cellLcm e.1 = cellLcm e.2

/-- Definitional unfolding of `MvPolynomial.IsHomogeneousAcyclicMatching`. -/
lemma isHomogeneousAcyclicMatching_def [Nontrivial k] (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) :
    IsHomogeneousAcyclicMatching I A =
      (IsTaylorMatching I A ∧ (morseDigraph I A).IsAcyclic ∧
        ∀ e ∈ A, cellLcm e.1 = cellLcm e.2) := rfl

@[grind =] theorem isHomogeneousAcyclicMatching_iff [Nontrivial k] {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} :
    IsHomogeneousAcyclicMatching I A ↔
      IsTaylorMatching I A ∧ (morseDigraph I A).IsAcyclic ∧
        ∀ e ∈ A, cellLcm e.1 = cellLcm e.2 := .rfl

/-- Extract `IsHomogeneousTaylorMatching` from `IsHomogeneousAcyclicMatching`. -/
theorem IsHomogeneousAcyclicMatching.isHomogeneousTaylorMatching [Nontrivial k]
    {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
    (h : IsHomogeneousAcyclicMatching I A) : IsHomogeneousTaylorMatching I A := ⟨h.1, h.2.2⟩

/-- Extract `IsAcyclicTaylorMatching` from `IsHomogeneousAcyclicMatching`. -/
theorem IsHomogeneousAcyclicMatching.isAcyclicTaylorMatching [Nontrivial k]
    {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
    (h : IsHomogeneousAcyclicMatching I A) : IsAcyclicTaylorMatching I A := ⟨h.1, h.2.1⟩

/-- A Taylor cell `σ` is `A`-critical (unmatched) if it occurs as neither first nor second
component of any pair in `A`. -/
def IsCriticalCell {I : Ideal (MvPolynomial V k)}
    (A : Set (TaylorCell I × TaylorCell I)) (σ : TaylorCell I) : Prop :=
  ∀ e ∈ A, σ ≠ e.1 ∧ σ ≠ e.2

/-- Definitional unfolding of `MvPolynomial.IsCriticalCell`. -/
lemma isCriticalCell_def {I : Ideal (MvPolynomial V k)}
    (A : Set (TaylorCell I × TaylorCell I)) (σ : TaylorCell I) :
    IsCriticalCell A σ = ∀ e ∈ A, σ ≠ e.1 ∧ σ ≠ e.2 := rfl

@[grind =] theorem isCriticalCell_iff {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {σ : TaylorCell I} :
    IsCriticalCell A σ ↔ ∀ e ∈ A, σ ≠ e.1 ∧ σ ≠ e.2 := .rfl

/-- `Finset` of `A`-critical Taylor cells of cardinality `i`. -/
noncomputable def criticalCellsOfCard (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (i : ℕ) : Finset (TaylorCell I) :=
  let _ := Classical.decPred fun σ : TaylorCell I ↦ σ.card = i ∧ IsCriticalCell A σ
  Finset.univ.filter fun σ ↦ σ.card = i ∧ IsCriticalCell A σ

/-- Definitional unfolding of `MvPolynomial.criticalCellsOfCard`. -/
lemma criticalCellsOfCard_def (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (i : ℕ) :
    criticalCellsOfCard I A i =
      (let _ := Classical.decPred fun σ : TaylorCell I ↦ σ.card = i ∧ IsCriticalCell A σ;
        Finset.univ.filter fun σ ↦ σ.card = i ∧ IsCriticalCell A σ) := rfl

@[simp, grind =] theorem mem_criticalCellsOfCard_iff {I : Ideal (MvPolynomial V k)}
    {A : Set (TaylorCell I × TaylorCell I)} {i : ℕ} {σ : TaylorCell I} :
    σ ∈ criticalCellsOfCard I A i ↔ σ.card = i ∧ IsCriticalCell A σ := by
  let _ := Classical.decPred fun τ : TaylorCell I ↦ τ.card = i ∧ IsCriticalCell A τ
  change σ ∈ Finset.univ.filter (fun τ : TaylorCell I ↦ τ.card = i ∧ IsCriticalCell A τ) ↔ _
  simp

/-- Number `morseRank I A i` of `A`-critical Taylor cells of cardinality `i` (rank of the `i`-th
free module in the discrete Morse complex). -/
noncomputable def morseRank (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (i : ℕ) : ℕ :=
  (criticalCellsOfCard I A i).card

/-- Definitional unfolding of `MvPolynomial.morseRank`. -/
lemma morseRank_def (I : Ideal (MvPolynomial V k))
    (A : Set (TaylorCell I × TaylorCell I)) (i : ℕ) :
    morseRank I A i = (criticalCellsOfCard I A i).card := rfl

section MatchingBasic
variable {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
/-- Every pair `(u, v) ∈ A` in a Taylor matching is an arc of `taylorDigraph I`. -/
theorem IsTaylorMatching.adj_of_mem (hA : IsTaylorMatching I A) {u v : TaylorCell I}
    (h : (u, v) ∈ A) : (taylorDigraph I).Adj u v := hA.1 (u, v) h

/-- Matched cells `(u, v) ∈ A` have distinct endpoints `u ≠ v`. -/
theorem IsTaylorMatching.ne_of_mem (hA : IsTaylorMatching I A) {u v : TaylorCell I}
    (h : (u, v) ∈ A) : u ≠ v := by
  have hc := (hA.adj_of_mem h).2; intro heq; subst heq; omega

/-- In a Taylor matching, the second endpoint of `(u, v) ∈ A` is uniquely determined by `u`. -/
theorem IsTaylorMatching.snd_eq_of_mem (hA : IsTaylorMatching I A) {u v₁ v₂ : TaylorCell I}
    (h₁ : (u, v₁) ∈ A) (h₂ : (u, v₂) ∈ A) : v₁ = v₂ := by
  by_contra hne
  exact (hA.2 (u, v₁) h₁ (u, v₂) h₂ (fun h ↦ hne (Prod.mk.inj h).2)).1 rfl

/-- In a Taylor matching, the first endpoint of `(u, v) ∈ A` is uniquely determined by `v`. -/
theorem IsTaylorMatching.fst_eq_of_mem (hA : IsTaylorMatching I A) {u₁ u₂ v : TaylorCell I}
    (h₁ : (u₁, v) ∈ A) (h₂ : (u₂, v) ∈ A) : u₁ = u₂ := by
  by_contra hne
  exact (hA.2 (u₁, v) h₁ (u₂, v) h₂ (fun h ↦ hne (Prod.mk.inj h).1)).2.2.2 rfl

/-- If `(u, v) ∈ A` in a Taylor matching, `v` cannot appear as the first endpoint of any pair in
`A`. -/
theorem IsTaylorMatching.not_mem_of_mem_right (hA : IsTaylorMatching I A) {u v : TaylorCell I}
    (h : (u, v) ∈ A) (w : TaylorCell I) : (v, w) ∉ A := fun hvw ↦
  (hA.2 (u, v) h (v, w) hvw (fun heq ↦ hA.ne_of_mem h (Prod.mk.inj heq).1)).2.2.1 rfl

/-- If `(u, v) ∈ A` in a Taylor matching, `u` cannot appear as the second endpoint of any pair in
`A`. -/
theorem IsTaylorMatching.not_mem_of_mem_left (hA : IsTaylorMatching I A) {u v : TaylorCell I}
    (h : (u, v) ∈ A) (w : TaylorCell I) : (w, u) ∉ A :=
  fun hwu ↦ hA.not_mem_of_mem_right hwu v h

@[simp] theorem isTaylorMatching_empty (I : Ideal (MvPolynomial V k)) : IsTaylorMatching I ∅ :=
  ⟨fun _ h ↦ False.elim h, fun _ h ↦ False.elim h⟩

@[simp] theorem isAcyclicTaylorMatching_empty (I : Ideal (MvPolynomial V k)) :
    IsAcyclicTaylorMatching I ∅ :=
  ⟨isTaylorMatching_empty I, by rw [morseDigraph_empty]; exact isAcyclic_taylorDigraph I⟩

@[simp] theorem isHomogeneousTaylorMatching_empty [Nontrivial k] (I : Ideal (MvPolynomial V k)) :
    IsHomogeneousTaylorMatching I ∅ :=
  ⟨isTaylorMatching_empty I, fun _ h ↦ False.elim h⟩

/-- The empty matching `∅` is always a homogeneous acyclic Taylor matching, recovering Taylor's
full resolution (`morseDigraph I ∅ = taylorDigraph I`). -/
@[simp] theorem isHomogeneousAcyclicMatching_empty [Nontrivial k] (I : Ideal (MvPolynomial V k)) :
    IsHomogeneousAcyclicMatching I ∅ :=
  ⟨isTaylorMatching_empty I, by rw [morseDigraph_empty]; exact isAcyclic_taylorDigraph I,
    fun _ h ↦ False.elim h⟩

@[simp] theorem isCriticalCell_empty_matching (σ : TaylorCell I) :
    IsCriticalCell (∅ : Set (TaylorCell I × TaylorCell I)) σ := fun _ h ↦ False.elim h
end MatchingBasic

section LowDegreeCriticality
variable [Nontrivial k] {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
/-- For a proper ideal `I ≠ ⊤` and any homogeneous Taylor matching `A`, the empty cell `∅` is
`A`-critical. -/
theorem isCriticalCell_empty_of_ne_top (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) : IsCriticalCell A ∅ := by
  rintro ⟨u, v⟩ huv
  have hadj := hA.1.adj_of_mem huv
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · dsimp only at hu; have hc := hadj.2; rw [← hu, Finset.card_empty] at hc; omega
  · dsimp only at hv; subst hv
    have hc := hadj.2; rw [Finset.card_empty, zero_add] at hc
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc.symm
    have hlcm := hA.2 ({m}, ∅) huv
    rw [cellLcm_singleton, cellLcm_empty] at hlcm
    exact coe_ne_one_of_ne_top hItop m hlcm

/-- For a proper ideal `I ≠ ⊤` and any homogeneous Taylor matching `A`, every singleton cell `{m}`
(`m ∈ 𝒢(I)`) is `A`-critical. -/
theorem isCriticalCell_singleton_of_ne_top (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) (m : minimalMonomialGenFinset I) :
    IsCriticalCell A {m} := by
  rintro ⟨u, v⟩ huv
  have hadj := hA.1.adj_of_mem huv
  refine ⟨fun hu ↦ ?_, fun hv ↦ ?_⟩
  · dsimp only at hu; subst hu
    have hc := hadj.2; rw [Finset.card_singleton] at hc
    have hv_eq : v = ∅ := Finset.card_eq_zero.mp (by omega)
    exact (isCriticalCell_empty_of_ne_top hItop hA ({m}, v) huv).2 hv_eq.symm
  · dsimp only at hv; subst hv; classical
    have hc := hadj.2; rw [Finset.card_singleton] at hc
    have hsd : (u \ {m}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hadj.1, Finset.card_singleton]; omega
    obtain ⟨m', hm'⟩ := Finset.card_eq_one.mp hsd
    have hm'_mem : m' ∈ u \ {m} := hm' ▸ Finset.mem_singleton_self m'
    have hm'_u : m' ∈ u := (Finset.mem_sdiff.mp hm'_mem).1
    have hm'_ne : m' ≠ m := by simpa using (Finset.mem_sdiff.mp hm'_mem).2
    have hdvd : (m' : MvPolynomial V k) ∣ (m : MvPolynomial V k) := by
      rw [← cellLcm_singleton m, ← hA.2 (u, {m}) huv]; exact coe_dvd_cellLcm_of_mem hm'_u
    exact hm'_ne (coe_dvd_coe_iff.mp hdvd)

/-- For `I ≠ ⊤` and any homogeneous Taylor matching `A`, `morseRank I A 0 = 1`. -/
theorem morseRank_zero_of_ne_top (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) : morseRank I A 0 = 1 := by
  have heq : criticalCellsOfCard I A 0 = {∅} := by
    ext σ; rw [mem_criticalCellsOfCard_iff, Finset.mem_singleton, Finset.card_eq_zero]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ isCriticalCell_empty_of_ne_top hItop hA⟩⟩
  rw [morseRank_def, heq, Finset.card_singleton]

/-- For `I ≠ ⊤` and any homogeneous Taylor matching `A`,
`morseRank I A 1 = (minimalMonomialGenFinset I).card`. -/
theorem morseRank_one_of_ne_top (hItop : I ≠ ⊤)
    (hA : IsHomogeneousTaylorMatching I A) :
    morseRank I A 1 = (minimalMonomialGenFinset I).card := by
  have heq : criticalCellsOfCard I A 1 =
      (Finset.univ : Finset (minimalMonomialGenFinset I)).map
        ⟨fun m ↦ {m}, fun _ _ h ↦ Finset.singleton_injective h⟩ := by
    ext σ; rw [mem_criticalCellsOfCard_iff, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    refine ⟨fun ⟨hc, _⟩ ↦ ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact ⟨Finset.card_singleton m, isCriticalCell_singleton_of_ne_top hItop hA m⟩
  rw [morseRank_def, heq, Finset.card_map, Finset.card_univ, Fintype.card_coe]
end LowDegreeCriticality

section WalkMonotonicity
variable [Nontrivial k] {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
/-- Under a homogeneous Taylor matching `A`, `cellLcmExp` is non-increasing along every directed
arc of `morseDigraph I A`. -/
theorem cellLcmExp_le_of_morseDigraph_adj (hA : IsHomogeneousTaylorMatching I A)
    {u v : TaylorCell I} (h : (morseDigraph I A).Adj u v) : cellLcmExp v ≤ cellLcmExp u := by
  rcases h with ⟨hadj, -⟩ | hvu
  exacts [cellLcmExp_mono hadj.1, (cellLcm_eq_cellLcm_iff.mp (hA.2 (v, u) hvu)).le]

/-- Under a homogeneous Taylor matching `A`, `cellLcmExp` is non-increasing along every directed
walk `P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v`. -/
theorem cellLcmExp_le_of_arrowWalk (hA : IsHomogeneousTaylorMatching I A)
    {u v : TaylorCell I} (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v) :
    cellLcmExp v ≤ cellLcmExp u := by
  induction P with
  | nil => exact le_rfl
  | cons _ e ih => exact (cellLcmExp_le_of_morseDigraph_adj hA e.down).trans ih

/-- Under a homogeneous Taylor matching `A`, every vertex visited by a closed directed walk in
`morseDigraph I A` has the same `cellLcmExp` as the basepoint. -/
theorem cellLcmExp_eq_of_mem_vertices_closed (hA : IsHomogeneousTaylorMatching I A)
    {u w : TaylorCell I} (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u u)
    (hw : w ∈ P.vertices) : cellLcmExp w = cellLcmExp u := by
  obtain ⟨P₁, P₂, rfl⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices _ ⟨(morseDigraph I A).AdjHom⟩ _ _ P _ hw
  exact le_antisymm (cellLcmExp_le_of_arrowWalk hA P₁) (cellLcmExp_le_of_arrowWalk hA P₂)

/-- Under a homogeneous Taylor matching `A`, every vertex visited by a closed directed walk in
`morseDigraph I A` has the same `cellLcm` as the basepoint. -/
theorem cellLcm_eq_of_mem_vertices_closed (hA : IsHomogeneousTaylorMatching I A)
    {u w : TaylorCell I} (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u u)
    (hw : w ∈ P.vertices) : cellLcm w = cellLcm u :=
  cellLcm_eq_cellLcm_iff.mpr (cellLcmExp_eq_of_mem_vertices_closed hA P hw)
end WalkMonotonicity

private lemma arrowWalk_uncons {α : Type*} {D : Digraph α} {u v : α}
    {P : TauCeti.ArrowWalk D.AdjHom u v} (h : P.length ≠ 0) :
    ∃ (w : α) (hw : D.Adj u w) (Q : TauCeti.ArrowWalk D.AdjHom w v),
      P = ((TauCeti.ArrowWalk.nil u).cons ⟨hw⟩).comp Q ∧ P.length = Q.length + 1 := by
  obtain ⟨w, e, Q, hP, hlen⟩ :=
    (@Quiver.Path.length_ne_zero_iff_eq_comp α ⟨D.AdjHom⟩ u v P).mp h
  exact ⟨w, e.down, Q, hP, hlen⟩

section HeightAndZigZag
variable {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
/-- Integer height invariant `morseHeight A σ = σ.card - [∃ η, (σ, η) ∈ A]` of a Taylor cell `σ`
under a matching `A`. -/
noncomputable def morseHeight (A : Set (TaylorCell I × TaylorCell I)) (σ : TaylorCell I) : ℤ :=
  (σ.card : ℤ) -
    (let _ := Classical.propDecidable (∃ η, (σ, η) ∈ A); if ∃ η, (σ, η) ∈ A then 1 else 0)

/-- Definitional unfolding of `MvPolynomial.morseHeight`. -/
lemma morseHeight_def (A : Set (TaylorCell I × TaylorCell I)) (σ : TaylorCell I) :
    morseHeight A σ = (σ.card : ℤ) -
      (let _ := Classical.propDecidable (∃ η, (σ, η) ∈ A);
        if ∃ η, (σ, η) ∈ A then 1 else 0) := rfl

lemma morseHeight_of_exists_mem (σ : TaylorCell I) (h : ∃ η, (σ, η) ∈ A) :
    morseHeight A σ = (σ.card : ℤ) - 1 := by rw [morseHeight_def, ite_eq_left h]

lemma morseHeight_of_not_exists_mem (σ : TaylorCell I) (h : ¬ ∃ η, (σ, η) ∈ A) :
    morseHeight A σ = (σ.card : ℤ) := by rw [morseHeight_def, ite_eq_right h, sub_zero]

lemma IsCriticalCell.morseHeight_eq_card {σ : TaylorCell I} (h : IsCriticalCell A σ) :
    morseHeight A σ = (σ.card : ℤ) :=
  morseHeight_of_not_exists_mem σ fun ⟨η, hη⟩ ↦ (h (σ, η) hη).1 rfl

/-- Under a Taylor matching `A`, `morseHeight A` is non-increasing along every directed arc of
`morseDigraph I A`. -/
theorem morseHeight_le_of_adj (hA : IsTaylorMatching I A) {u v : TaylorCell I}
    (h : (morseDigraph I A).Adj u v) : morseHeight A v ≤ morseHeight A u := by
  rcases h with ⟨hadj, _⟩ | hvu
  · have hc : v.card + 1 = u.card := hadj.2
    by_cases hu : ∃ η, (u, η) ∈ A <;> by_cases hv : ∃ η, (v, η) ∈ A
    · rw [morseHeight_of_exists_mem u hu, morseHeight_of_exists_mem v hv]; omega
    · rw [morseHeight_of_exists_mem u hu, morseHeight_of_not_exists_mem v hv]; omega
    · rw [morseHeight_of_not_exists_mem u hu, morseHeight_of_exists_mem v hv]; omega
    · rw [morseHeight_of_not_exists_mem u hu, morseHeight_of_not_exists_mem v hv]; omega
  · have hc : u.card + 1 = v.card := (hA.adj_of_mem hvu).2
    rw [morseHeight_of_exists_mem v ⟨u, hvu⟩,
      morseHeight_of_not_exists_mem u (fun ⟨η, hη⟩ ↦ hA.not_mem_of_mem_right hvu η hη)]; omega

/-- Under a Taylor matching `A`, `morseHeight A` is non-increasing along every directed walk in
`morseDigraph I A`. -/
theorem morseHeight_le_of_arrowWalk (hA : IsTaylorMatching I A) {u v : TaylorCell I}
    (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v) :
    morseHeight A v ≤ morseHeight A u := by
  induction P with
  | nil => exact le_rfl
  | cons _ e ih => exact (morseHeight_le_of_adj hA e.down).trans ih

/-- **Equality characterization for `morseHeight`.** Along an arc `(morseDigraph I A).Adj u v` of a
Taylor matching `A`, `morseHeight A v = morseHeight A u` holds if and only if either `(v, u) ∈ A`
(an upward reversed matching step) or `(u, v)` is an unmatched downward Taylor arc from a
down-matched cell `u` to a cell `v` that is not down-matched. -/
theorem morseHeight_eq_of_adj_iff (hA : IsTaylorMatching I A) {u v : TaylorCell I}
    (h : (morseDigraph I A).Adj u v) :
    morseHeight A v = morseHeight A u ↔
      (v, u) ∈ A ∨
        ((taylorDigraph I).Adj u v ∧ (u, v) ∉ A ∧
          (∃ η, (u, η) ∈ A) ∧ ¬ ∃ η, (v, η) ∈ A) := by
  constructor
  · intro heq; rcases h with ⟨hadj, huv⟩ | hvu
    · have hc : v.card + 1 = u.card := hadj.2
      refine Or.inr ⟨hadj, huv, ?_, ?_⟩
      · by_contra hu; rw [morseHeight_of_not_exists_mem u hu] at heq
        by_cases hv : ∃ η, (v, η) ∈ A
        · rw [morseHeight_of_exists_mem v hv] at heq; omega
        · rw [morseHeight_of_not_exists_mem v hv] at heq; omega
      · intro hv; rw [morseHeight_of_exists_mem v hv] at heq
        by_cases hu : ∃ η, (u, η) ∈ A
        · rw [morseHeight_of_exists_mem u hu] at heq; omega
        · rw [morseHeight_of_not_exists_mem u hu] at heq; omega
    · exact Or.inl hvu
  · rintro (hvu | ⟨hadj, -, hu, hv⟩)
    · have hc : u.card + 1 = v.card := (hA.adj_of_mem hvu).2
      rw [morseHeight_of_exists_mem v ⟨u, hvu⟩,
        morseHeight_of_not_exists_mem u (fun ⟨η, hη⟩ ↦ hA.not_mem_of_mem_right hvu η hη)]; omega
    · have hc : v.card + 1 = u.card := hadj.2
      rw [morseHeight_of_exists_mem u hu, morseHeight_of_not_exists_mem v hv]; omega

/-- **Zig-zag structure (a).** If `σ'` is down-matched (`∃ η, (σ', η) ∈ A`) and `σ''` is
`A`-critical of the same cardinality `σ'.card = σ''.card`, there is no directed walk from `σ'` to
`σ''` in `morseDigraph I A`. -/
theorem isEmpty_arrowWalk_of_mem_matching_left (hA : IsTaylorMatching I A)
    {σ' σ'' : TaylorCell I} (hcrit : IsCriticalCell A σ'') (hcard : σ'.card = σ''.card)
    (hmatch : ∃ η, (σ', η) ∈ A) :
    IsEmpty (TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'') := by
  refine ⟨fun P ↦ ?_⟩
  have hle := morseHeight_le_of_arrowWalk hA P
  rw [hcrit.morseHeight_eq_card, morseHeight_of_exists_mem σ' hmatch, hcard] at hle; omega

/-- **Zig-zag structure (b).** If both `σ'` and `σ''` are `A`-critical of the same cardinality
`σ'.card = σ''.card`, every directed walk from `σ'` to `σ''` in `morseDigraph I A` has `σ' = σ''`
and length `0`. -/
theorem eq_and_length_eq_zero_of_isCriticalCell (hA : IsTaylorMatching I A)
    {σ' σ'' : TaylorCell I} (hcrit' : IsCriticalCell A σ') (hcrit'' : IsCriticalCell A σ'')
    (hcard : σ'.card = σ''.card)
    (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'') :
    σ' = σ'' ∧ P.length = 0 := by
  have hlen : P.length = 0 := by
    by_contra hne
    obtain ⟨w, hadj, P', -, -⟩ := arrowWalk_uncons hne
    have heq_end : morseHeight A σ'' = morseHeight A σ' := by
      rw [hcrit'.morseHeight_eq_card, hcrit''.morseHeight_eq_card, hcard]
    have heq_step : morseHeight A w = morseHeight A σ' :=
      le_antisymm (morseHeight_le_of_adj hA hadj) (heq_end ▸ morseHeight_le_of_arrowWalk hA P')
    rcases (morseHeight_eq_of_adj_iff hA hadj).mp heq_step with hwσ' | ⟨-, -, ⟨η, hη⟩, -⟩
    exacts [(hcrit' (w, σ') hwσ').2 rfl, (hcrit' (σ', η) hη).1 rfl]
  exact ⟨@Quiver.Path.eq_of_length_zero _ ⟨(morseDigraph I A).AdjHom⟩ _ _ P hlen, hlen⟩

/-- Every closed directed walk at an `A`-critical cell `σ''` in `morseDigraph I A` equals
`TauCeti.ArrowWalk.nil σ''`. -/
theorem arrowWalk_eq_nil_of_isCriticalCell (hA : IsTaylorMatching I A)
    {σ'' : TaylorCell I} (hcrit : IsCriticalCell A σ'')
    (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ'' σ'') :
    P = TauCeti.ArrowWalk.nil σ'' :=
  @Quiver.Path.eq_nil_of_length_zero _ ⟨(morseDigraph I A).AdjHom⟩ _ P
    (eq_and_length_eq_zero_of_isCriticalCell hA hcrit hcrit rfl P).2

/-- **Zig-zag structure (c).** If `(τ, σ') ∈ A` and `σ''` is `A`-critical with
`σ'.card = σ''.card`, every directed walk `P` from `σ'` to `σ''` in `morseDigraph I A` decomposes
uniquely as `σ' → τ → η` followed by a walk `Q` from `η` to `σ''`, where
`(taylorDigraph I).Adj τ η`, `(τ, η) ∉ A`, and `η.card = σ'.card`. -/
theorem exists_unique_zigzag_of_mem_matching (hA : IsTaylorMatching I A)
    {τ σ' σ'' : TaylorCell I} (hτ : (τ, σ') ∈ A) (hcrit : IsCriticalCell A σ'')
    (hcard : σ'.card = σ''.card)
    (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'') :
    ∃! p : Σ η : {η : TaylorCell I // (taylorDigraph I).Adj τ η ∧ (τ, η) ∉ A ∧
        η.card = σ'.card}, TauCeti.ArrowWalk (morseDigraph I A).AdjHom η.val σ'',
      P = ((TauCeti.ArrowWalk.nil σ').cons ⟨(morseDigraph_adj I A σ' τ).mpr (Or.inr hτ)⟩).comp
        (((TauCeti.ArrowWalk.nil τ).cons
          ⟨(morseDigraph_adj I A τ p.1.val).mpr
              (Or.inl ⟨p.1.property.1, p.1.property.2.1⟩)⟩).comp p.2) := by
  have hσ'_nd : ¬ ∃ ξ, (σ', ξ) ∈ A := fun ⟨ξ, hξ⟩ ↦ hA.not_mem_of_mem_right hτ ξ hξ
  have hH_eq : morseHeight A σ'' = morseHeight A σ' := by
    rw [hcrit.morseHeight_eq_card, morseHeight_of_not_exists_mem σ' hσ'_nd, hcard]
  have hlen₀ : P.length ≠ 0 := fun h0 ↦ (hcrit (τ, σ') hτ).2
    (@Quiver.Path.eq_of_length_zero _ ⟨(morseDigraph I A).AdjHom⟩ _ _ P h0).symm
  obtain ⟨w₁, hw₁, P₁, rfl, -⟩ := arrowWalk_uncons hlen₀
  have hH_w₁ : morseHeight A w₁ = morseHeight A σ' :=
    le_antisymm (morseHeight_le_of_adj hA hw₁) (hH_eq ▸ morseHeight_le_of_arrowWalk hA P₁)
  have hw₁_mem : (w₁, σ') ∈ A := by
    rcases (morseHeight_eq_of_adj_iff hA hw₁).mp hH_w₁ with hm | ⟨-, -, hd, -⟩
    exacts [hm, False.elim (hσ'_nd hd)]
  have hw₁_eq : w₁ = τ := hA.fst_eq_of_mem hw₁_mem hτ
  subst hw₁_eq
  have hlen₁ : P₁.length ≠ 0 := fun h0 ↦ (hcrit (w₁, σ') hτ).1
    (@Quiver.Path.eq_of_length_zero _ ⟨(morseDigraph I A).AdjHom⟩ _ _ P₁ h0).symm
  obtain ⟨η, hη, Q, rfl, -⟩ := arrowWalk_uncons hlen₁
  have hH_η : morseHeight A η = morseHeight A w₁ :=
    le_antisymm (morseHeight_le_of_adj hA hη)
      (hH_w₁.symm ▸ hH_eq ▸ morseHeight_le_of_arrowWalk hA Q)
  have hη_prop : (taylorDigraph I).Adj w₁ η ∧ (w₁, η) ∉ A ∧ η.card = σ'.card := by
    rcases (morseHeight_eq_of_adj_iff hA hη).mp hH_η with hητ | ⟨hadj, hnot, -, -⟩
    · exact False.elim (hA.not_mem_of_mem_left hτ η hητ)
    · have hc₁ := hadj.2; have hc₂ := (hA.adj_of_mem hτ).2; exact ⟨hadj, hnot, by omega⟩
  refine ⟨⟨⟨η, hη_prop⟩, Q⟩, rfl, ?_⟩
  rintro ⟨⟨η', hη'_prop⟩, Q'⟩ hEq
  have hvert := congrArg TauCeti.ArrowWalk.vertices hEq
  have hv₁ : TauCeti.ArrowWalk.vertices
      (((TauCeti.ArrowWalk.nil σ').cons ⟨hw₁⟩).comp
        (((TauCeti.ArrowWalk.nil w₁).cons ⟨hη⟩).comp Q)) = σ' :: w₁ :: Q.vertices :=
    (TauCeti.ArrowWalk.vertices_nil_cons_comp ⟨hw₁⟩ _).trans
      (congrArg (σ' :: ·) (TauCeti.ArrowWalk.vertices_nil_cons_comp ⟨hη⟩ Q))
  have hv₂ : TauCeti.ArrowWalk.vertices
      (((TauCeti.ArrowWalk.nil σ').cons ⟨(morseDigraph_adj I A σ' w₁).mpr (Or.inr hτ)⟩).comp
        (((TauCeti.ArrowWalk.nil w₁).cons
          ⟨(morseDigraph_adj I A w₁ η').mpr (Or.inl ⟨hη'_prop.1, hη'_prop.2.1⟩)⟩).comp Q')) =
        σ' :: w₁ :: Q'.vertices :=
    (TauCeti.ArrowWalk.vertices_nil_cons_comp _ _).trans
      (congrArg (σ' :: ·) (TauCeti.ArrowWalk.vertices_nil_cons_comp _ Q'))
  rw [hv₁, hv₂, List.cons.injEq, List.cons.injEq] at hvert
  have hQ_vert : Q.vertices = Q'.vertices := hvert.2.2
  have hhead := congrArg List.head? hQ_vert
  rw [@Quiver.Path.vertices_head? _ ⟨(morseDigraph I A).AdjHom⟩ _ _ Q,
    @Quiver.Path.vertices_head? _ ⟨(morseDigraph I A).AdjHom⟩ _ _ Q', Option.some_inj] at hhead
  subst hhead
  exact Sigma.ext (Subtype.ext rfl)
    (heq_of_eq (TauCeti.ArrowWalk.vertices_injective hQ_vert.symm))

/-- Bundled zig-zag decomposition equivalence between directed walks `σ' ↝ σ''` (with `(τ, σ') ∈ A`
and `σ''` critical of cardinality `σ'.card`) and pairs `(η, Q)` where `τ → η` is an unmatched
downward Taylor arc and `Q : η ↝ σ''`. -/
noncomputable def zigzagArrowWalkEquiv (hA : IsTaylorMatching I A)
    {τ σ' σ'' : TaylorCell I} (hτ : (τ, σ') ∈ A) (hcrit : IsCriticalCell A σ'')
    (hcard : σ'.card = σ''.card) :
    TauCeti.ArrowWalk (morseDigraph I A).AdjHom σ' σ'' ≃
      Σ η : {η : TaylorCell I // (taylorDigraph I).Adj τ η ∧ (τ, η) ∉ A ∧
        η.card = σ'.card},
        TauCeti.ArrowWalk (morseDigraph I A).AdjHom η.val σ'' where
  toFun P := (exists_unique_zigzag_of_mem_matching hA hτ hcrit hcard P).choose
  invFun p :=
    ((TauCeti.ArrowWalk.nil σ').cons ⟨(morseDigraph_adj I A σ' τ).mpr (Or.inr hτ)⟩).comp
      (((TauCeti.ArrowWalk.nil τ).cons
        ⟨(morseDigraph_adj I A τ p.1.val).mpr
            (Or.inl ⟨p.1.property.1, p.1.property.2.1⟩)⟩).comp p.2)
  left_inv P := (exists_unique_zigzag_of_mem_matching hA hτ hcrit hcard P).choose_spec.1.symm
  right_inv p := by
    let hex := exists_unique_zigzag_of_mem_matching hA hτ hcrit hcard
      (((TauCeti.ArrowWalk.nil σ').cons ⟨(morseDigraph_adj I A σ' τ).mpr (Or.inr hτ)⟩).comp
        (((TauCeti.ArrowWalk.nil τ).cons
          ⟨(morseDigraph_adj I A τ p.1.val).mpr
              (Or.inl ⟨p.1.property.1, p.1.property.2.1⟩)⟩).comp p.2))
    exact (hex.choose_spec.2 p rfl).symm

@[simp, grind =] theorem zigzagArrowWalkEquiv_symm_apply (hA : IsTaylorMatching I A)
    {τ σ' σ'' : TaylorCell I} (hτ : (τ, σ') ∈ A) (hcrit : IsCriticalCell A σ'')
    (hcard : σ'.card = σ''.card)
    (p : Σ η : {η : TaylorCell I // (taylorDigraph I).Adj τ η ∧ (τ, η) ∉ A ∧
        η.card = σ'.card}, TauCeti.ArrowWalk (morseDigraph I A).AdjHom η.val σ'') :
    (zigzagArrowWalkEquiv hA hτ hcrit hcard).symm p =
      ((TauCeti.ArrowWalk.nil σ').cons ⟨(morseDigraph_adj I A σ' τ).mpr (Or.inr hτ)⟩).comp
        (((TauCeti.ArrowWalk.nil τ).cons
          ⟨(morseDigraph_adj I A τ p.1.val).mpr
              (Or.inl ⟨p.1.property.1, p.1.property.2.1⟩)⟩).comp p.2) := rfl
end HeightAndZigZag

section ZigZagAcyclicity
variable [Nontrivial k] {I : Ideal (MvPolynomial V k)} {A : Set (TaylorCell I × TaylorCell I)}
/-- **Zig-zag acyclicity criterion.** Over `[Nontrivial k]`, let `A` be a homogeneous Taylor
matching and `Φ : TaylorCell I → ℕ` be a ranking function that strictly decreases (`Φ η₂ < Φ η₁`)
across every homogeneous matched zig-zag `(τ, η₁) ∈ A` and `τ → η₂` (`η₂ ≠ η₁`,
`cellLcm τ = cellLcm η₂`, and `η₂` up-matched in `A`). Then `morseDigraph I A` is acyclic. -/
theorem isAcyclic_morseDigraph_of_zigzag_lt (hA : IsHomogeneousTaylorMatching I A)
    (Φ : TaylorCell I → ℕ)
    (hΦ : ∀ ⦃τ η₁ η₂ : TaylorCell I⦄, (τ, η₁) ∈ A → (taylorDigraph I).Adj τ η₂ →
      η₂ ≠ η₁ → cellLcm τ = cellLcm η₂ → (∃ τ', (τ', η₂) ∈ A) → Φ η₂ < Φ η₁) :
    (morseDigraph I A).IsAcyclic := by
  have hchain : ∀ (n : ℕ) {η₁ η₂ : TaylorCell I}
      (W : TauCeti.ArrowWalk (morseDigraph I A).AdjHom η₁ η₂),
      W.length = n → 0 < n → morseHeight A η₂ = morseHeight A η₁ → cellLcm η₂ = cellLcm η₁ →
      (¬ ∃ ξ, (η₁, ξ) ∈ A) → (∃ τ', (τ', η₂) ∈ A) → Φ η₂ < Φ η₁ := by
    intro n; induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro η₁ η₂ W hlen hpos hH hL hnd₁ hup₂
    obtain ⟨τ, hτ_adj, W₁, rfl, hlen₁⟩ := arrowWalk_uncons (hlen ▸ hpos.ne')
    have hH_τ : morseHeight A τ = morseHeight A η₁ :=
      le_antisymm (morseHeight_le_of_adj hA.1 hτ_adj) (hH ▸ morseHeight_le_of_arrowWalk hA.1 W₁)
    have hL_τ : cellLcm τ = cellLcm η₁ := cellLcm_eq_cellLcm_iff.mpr <| le_antisymm
      (cellLcmExp_le_of_morseDigraph_adj hA hτ_adj)
      ((cellLcm_eq_cellLcm_iff.mp hL).symm ▸ cellLcmExp_le_of_arrowWalk hA W₁)
    have hτ_mem : (τ, η₁) ∈ A := by
      rcases (morseHeight_eq_of_adj_iff hA.1 hτ_adj).mp hH_τ with hτ | ⟨-, -, hd, -⟩
      exacts [hτ, False.elim (hnd₁ hd)]
    have hW₁_ne : W₁.length ≠ 0 := fun h0 ↦ by
      obtain rfl := @Quiver.Path.eq_of_length_zero _ ⟨(morseDigraph I A).AdjHom⟩ _ _ W₁ h0
      obtain ⟨τ', hτ'⟩ := hup₂
      exact hA.1.not_mem_of_mem_left hτ_mem τ' hτ'
    obtain ⟨η', hη'_adj, W₂, rfl, hlen₂⟩ := arrowWalk_uncons hW₁_ne
    have hH_η' : morseHeight A η' = morseHeight A τ :=
      le_antisymm (morseHeight_le_of_adj hA.1 hη'_adj)
        (hH_τ.symm ▸ hH ▸ morseHeight_le_of_arrowWalk hA.1 W₂)
    have hL_η' : cellLcm η' = cellLcm τ := cellLcm_eq_cellLcm_iff.mpr <| le_antisymm
      (cellLcmExp_le_of_morseDigraph_adj hA hη'_adj)
      ((cellLcm_eq_cellLcm_iff.mp hL_τ) ▸ (cellLcm_eq_cellLcm_iff.mp hL).symm ▸
        cellLcmExp_le_of_arrowWalk hA W₂)
    have hη'_step : (taylorDigraph I).Adj τ η' ∧ (τ, η') ∉ A ∧ ¬ ∃ ξ, (η', ξ) ∈ A := by
      rcases (morseHeight_eq_of_adj_iff hA.1 hη'_adj).mp hH_η' with hη'τ | ⟨hadj, hnot, -, hnd⟩
      exacts [False.elim (hA.1.not_mem_of_mem_left hτ_mem η' hη'τ), ⟨hadj, hnot, hnd⟩]
    have hη'_ne : η' ≠ η₁ := fun heq ↦ hη'_step.2.1 (heq ▸ hτ_mem)
    by_cases hW₂_zero : W₂.length = 0
    · obtain rfl := @Quiver.Path.eq_of_length_zero _ ⟨(morseDigraph I A).AdjHom⟩ _ _ W₂ hW₂_zero
      exact hΦ hτ_mem hη'_step.1 hη'_ne hL_η'.symm hup₂
    · obtain ⟨τ'', hτ''_adj, W₃, hW₂_eq, -⟩ := arrowWalk_uncons hW₂_zero
      have hH_τ'' : morseHeight A τ'' = morseHeight A η' := by
        refine le_antisymm (morseHeight_le_of_adj hA.1 hτ''_adj) ?_
        have hW₃ := morseHeight_le_of_arrowWalk hA.1 W₃
        rw [hH, ← hH_τ, ← hH_η'] at hW₃; exact hW₃
      have hη'_up : ∃ τ'', (τ'', η') ∈ A := by
        rcases (morseHeight_eq_of_adj_iff hA.1 hτ''_adj).mp hH_τ'' with hmem | ⟨-, -, hd, -⟩
        exacts [⟨τ'', hmem⟩, False.elim (hη'_step.2.2 hd)]
      exact (ih W₂.length (by omega) W₂ rfl (Nat.pos_of_ne_zero hW₂_zero)
        (hH.trans (hH_τ.symm.trans hH_η'.symm)) (hL.trans (hL_τ.symm.trans hL_η'.symm))
        hη'_step.2.2 hup₂).trans (hΦ hτ_mem hη'_step.1 hη'_ne hL_η'.symm hη'_up)
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  intro u₀ C₀; by_contra hlen₀
  suffices hex : ∃ (η₀ : TaylorCell I) (C : TauCeti.ArrowWalk (morseDigraph I A).AdjHom η₀ η₀),
      0 < C.length ∧ ¬ ∃ ξ, (η₀, ξ) ∈ A by
    obtain ⟨η₀, C, hCpos, hnd⟩ := hex
    obtain ⟨τ₀, hτ₀_adj, C', -, -⟩ := arrowWalk_uncons hCpos.ne'
    have hH₀ : morseHeight A τ₀ = morseHeight A η₀ :=
      le_antisymm (morseHeight_le_of_adj hA.1 hτ₀_adj) (morseHeight_le_of_arrowWalk hA.1 C')
    have hup₀ : ∃ τ', (τ', η₀) ∈ A := by
      rcases (morseHeight_eq_of_adj_iff hA.1 hτ₀_adj).mp hH₀ with hmem | ⟨-, -, hd, -⟩
      exacts [⟨τ₀, hmem⟩, False.elim (hnd hd)]
    exact lt_irrefl (Φ η₀) (hchain C.length C rfl hCpos rfl rfl hnd hup₀)
  by_cases hu₀ : ∃ ξ, (u₀, ξ) ∈ A
  · obtain ⟨v₀, hv₀_adj, C₁, -, -⟩ := arrowWalk_uncons hlen₀
    have hHv : morseHeight A v₀ = morseHeight A u₀ :=
      le_antisymm (morseHeight_le_of_adj hA.1 hv₀_adj) (morseHeight_le_of_arrowWalk hA.1 C₁)
    have hv₀_nd : ¬ ∃ ξ, (v₀, ξ) ∈ A := by
      rcases (morseHeight_eq_of_adj_iff hA.1 hv₀_adj).mp hHv with hmem | ⟨-, -, -, hnd⟩
      · obtain ⟨ξ, hξ⟩ := hu₀; exact False.elim (hA.1.not_mem_of_mem_right hmem ξ hξ)
      · exact hnd
    refine ⟨v₀, C₁.cons ⟨hv₀_adj⟩, ?_, hv₀_nd⟩
    change @Quiver.Path.length _ ⟨(morseDigraph I A).AdjHom⟩ _ _ C₁ + 1 > 0; omega
  · exact ⟨u₀, C₀, Nat.pos_of_ne_zero hlen₀, hu₀⟩

/-- Bundled corollary of `isAcyclic_morseDigraph_of_zigzag_lt` producing
`IsHomogeneousAcyclicMatching I A`. -/
theorem isHomogeneousAcyclicMatching_of_zigzag_lt (hA : IsHomogeneousTaylorMatching I A)
    (Φ : TaylorCell I → ℕ)
    (hΦ : ∀ ⦃τ η₁ η₂ : TaylorCell I⦄, (τ, η₁) ∈ A → (taylorDigraph I).Adj τ η₂ →
      η₂ ≠ η₁ → cellLcm τ = cellLcm η₂ → (∃ τ', (τ', η₂) ∈ A) → Φ η₂ < Φ η₁) :
    IsHomogeneousAcyclicMatching I A :=
  ⟨hA.1, isAcyclic_morseDigraph_of_zigzag_lt hA Φ hΦ, hA.2⟩
end ZigZagAcyclicity

section GradientWeightsAndFiniteness
variable {I : Ideal (MvPolynomial V k)}
/-- Signed weight `gradientArcWeight ord A u v ∈ {-1, 0, 1}` of an arc `u → v` in
`morseDigraph I A`: `- [v : u]` on upward reversed matching arcs `(v, u) ∈ A`, and `[u : v]`
otherwise. -/
noncomputable def gradientArcWeight (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) (u v : TaylorCell I) : ℤ := by
  classical exact if (v, u) ∈ A then -cellIncidence ord v u else cellIncidence ord u v

/-- Definitional unfolding of `MvPolynomial.gradientArcWeight`. -/
lemma gradientArcWeight_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) (u v : TaylorCell I) :
    gradientArcWeight ord A u v =
      (by classical exact if (v, u) ∈ A then -cellIncidence ord v u else cellIncidence ord u v) :=
  rfl

@[simp, grind =] theorem gradientArcWeight_of_mem (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} {u v : TaylorCell I} (h : (v, u) ∈ A) :
    gradientArcWeight ord A u v = -cellIncidence ord v u := by
  rw [gradientArcWeight_def, ite_eq_left h]

theorem gradientArcWeight_of_notMem (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} {u v : TaylorCell I} (h : (v, u) ∉ A) :
    gradientArcWeight ord A u v = cellIncidence ord u v := by
  rw [gradientArcWeight_def, ite_eq_right h]

/-- Multiplicative signed weight `gradientPathMul ord A P : ℤ` along a directed walk
`P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v`. -/
noncomputable def gradientPathMul (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) {u v : TaylorCell I}
    (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v) : ℤ :=
  (P.arrows.map fun a ↦ gradientArcWeight ord A a.1 a.2.1).prod

/-- Definitional unfolding of `MvPolynomial.gradientPathMul`. -/
lemma gradientPathMul_def (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) {u v : TaylorCell I}
    (P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v) :
    gradientPathMul ord A P =
      (P.arrows.map fun a ↦ gradientArcWeight ord A a.1 a.2.1).prod := rfl

@[simp, grind =] theorem gradientPathMul_nil (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) (u : TaylorCell I) :
    gradientPathMul ord A (TauCeti.ArrowWalk.nil u) = 1 := by
  rw [gradientPathMul_def, TauCeti.ArrowWalk.arrows_nil]; rfl

@[simp, grind =] theorem gradientPathMul_cons (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) {u w v : TaylorCell I}
    (p : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u w)
    (e : (morseDigraph I A).AdjHom w v) :
    gradientPathMul ord A (p.cons e) =
      gradientPathMul ord A p * gradientArcWeight ord A w v := by
  rw [gradientPathMul_def, gradientPathMul_def, TauCeti.ArrowWalk.arrows_cons, List.map_append,
    List.prod_append, List.map_singleton, List.prod_singleton]

@[simp, grind =] theorem gradientPathMul_comp (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) {u w v : TaylorCell I}
    (p : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u w)
    (q : TauCeti.ArrowWalk (morseDigraph I A).AdjHom w v) :
    gradientPathMul ord A (p.comp q) =
      gradientPathMul ord A p * gradientPathMul ord A q := by
  rw [gradientPathMul_def, gradientPathMul_def, gradientPathMul_def, TauCeti.ArrowWalk.arrows_comp,
    List.map_append, List.prod_append]

/-- Walk-concatenation multiplicativity alias for `gradientPathMul`. -/
theorem gradientPathMul_append (ord : LinearOrder (minimalMonomialGenFinset I))
    (A : Set (TaylorCell I × TaylorCell I)) {u w v : TaylorCell I}
    (p : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u w)
    (q : TauCeti.ArrowWalk (morseDigraph I A).AdjHom w v) :
    gradientPathMul ord A (p.comp q) =
      gradientPathMul ord A p * gradientPathMul ord A q :=
  gradientPathMul_comp ord A p q

/-- When `morseDigraph I A` is acyclic, the type `TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v`
of directed gradient walks between any two Taylor cells `u, v` is finite. -/
theorem finite_arrowWalk_of_isAcyclic {A : Set (TaylorCell I × TaylorCell I)}
    (hAc : (morseDigraph I A).IsAcyclic) (u v : TaylorCell I) :
    Finite (TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v) := by
  let N := Fintype.card (TaylorCell I)
  have hlen : ∀ P : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v,
      P.vertices.length < N + 1 := fun P ↦ by
    classical
    exact Nat.lt_succ_of_le
      ((TauCeti.ArrowWalk.isPath_def P).mp (hAc.isPath_arrowWalk P)).length_le_card
  let enc : TauCeti.ArrowWalk (morseDigraph I A).AdjHom u v →
      Fin (N + 1) → Option (TaylorCell I) :=
    fun P i ↦ P.vertices[i.val]?
  refine Finite.of_injective enc fun P Q hPQ ↦ TauCeti.ArrowWalk.vertices_injective ?_
  refine List.ext_getElem? fun j ↦ ?_
  by_cases hj : j < N + 1
  · exact congrFun hPQ ⟨j, hj⟩
  · rw [List.getElem?_eq_none (by have := hlen P; omega),
      List.getElem?_eq_none (by have := hlen Q; omega)]
end GradientWeightsAndFiniteness
end MorseTheory

/-! ### 4. Concrete `Fin 2` over `ℚ` Benchmark Witnesses -/

section Witnesses
/-- Benchmark ideal `I = (X 0, X 1)` in `MvPolynomial (Fin 2) ℚ`. -/
noncomputable def mrWitnessIdeal : Ideal (MvPolynomial (Fin 2) ℚ) :=
  Ideal.span {X 0, X 1}

private lemma mrWitnessIdeal_eq_range :
    mrWitnessIdeal =
      Ideal.span (Set.range fun i : Fin 2 ↦ monomial (Finsupp.single i 1) (1 : ℚ)) := by
  have hrng : (Set.range fun i : Fin 2 ↦ monomial (Finsupp.single i 1) (1 : ℚ)) = {X 0, X 1} := by
    ext p
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two, X]
    tauto
  rw [mrWitnessIdeal, hrng]

private lemma mrWitness_inj :
    Function.Injective (fun i : Fin 2 ↦ Finsupp.single i (1 : ℕ)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl |
    (have hc := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hij; simp at hc)

private lemma mrWitness_anti :
    Pairwise (fun i j : Fin 2 ↦ ¬ Finsupp.single i (1 : ℕ) ≤ Finsupp.single j 1) := by
  intro i j hij hle
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · have h0 := hle 0; simp at h0
  · have h1 := hle 1; simp at h1
  · exact hij rfl

/-- Properness of `mrWitnessIdeal = (X 0, X 1)` in `MvPolynomial (Fin 2) ℚ`. -/
theorem mrWitnessIdeal_ne_top : mrWitnessIdeal ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ mrWitnessIdeal := htop ▸ Submodule.mem_top
  rw [mrWitnessIdeal_eq_range, ← Set.image_univ, ← Set.image_image
    (g := fun α : Fin 2 →₀ ℕ ↦ monomial α (1 : ℚ)) (f := fun i : Fin 2 ↦ Finsupp.single i 1),
    mem_ideal_span_monomial_image] at h1
  have hmem0 : (0 : Fin 2 →₀ ℕ) ∈ (1 : MvPolynomial (Fin 2) ℚ).support := by
    classical
    rw [one_def, support_monomial, ite_eq_right one_ne_zero]; exact Finset.mem_singleton_self 0
  obtain ⟨_, ⟨i, -, rfl⟩, hle⟩ := h1 0 hmem0
  have hi := hle i; simp at hi

/-- Explicit benchmark verification on `MvPolynomial (Fin 2) ℚ` for `I = (X 0, X 1)`:
`#𝒢(I) = 2`, the top Taylor `2`-cell has `cellLcm = X 0 * X 1`, its two codimension-one faces
carry opposite incidence signs `+1` and `-1`, and the empty homogeneous acyclic matching gives
Morse ranks `1, 2`. -/
theorem mrWitnessIdeal_properties :
    (minimalMonomialGenFinset mrWitnessIdeal).card = 2 ∧
      morseRank mrWitnessIdeal ∅ 0 = 1 ∧
      morseRank mrWitnessIdeal ∅ 1 = 2 ∧
      (∃ (ord : LinearOrder (minimalMonomialGenFinset mrWitnessIdeal))
        (σ : TaylorCell mrWitnessIdeal) (g₀ g₁ : minimalMonomialGenFinset mrWitnessIdeal),
        g₀ ≠ g₁ ∧ cellLcm σ = X 0 * X 1 ∧
        cellIncidence ord σ {g₀} = 1 ∧ cellIncidence ord σ {g₁} = -1) := by
  let e := minimalMonomialGenEquivOfAntichain mrWitness_inj mrWitness_anti mrWitnessIdeal_eq_range
  have hcard : (minimalMonomialGenFinset mrWitnessIdeal).card = 2 := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_congr e.symm
  refine ⟨hcard,
    morseRank_zero_of_ne_top mrWitnessIdeal_ne_top (isHomogeneousTaylorMatching_empty _),
    by rw [morseRank_one_of_ne_top mrWitnessIdeal_ne_top (isHomogeneousTaylorMatching_empty _),
      hcard], ?_⟩
  let ord := linearOrderOfEquiv e
  let _ := ord
  let g₀ := e 0
  let g₁ := e 1
  have hg_ne : g₀ ≠ g₁ := e.injective.ne (by decide)
  have hg_lt : g₀ < g₁ := by
    change @LT.lt _ (linearOrderOfEquiv e).toLT (e 0) (e 1)
    rw [linearOrderOfEquiv_apply_lt_iff]; decide
  let σ : TaylorCell mrWitnessIdeal := {g₀, g₁}
  refine ⟨ord, σ, g₀, g₁, hg_ne, ?_, ?_, ?_⟩
  · rw [cellLcm_def, show σ = insert g₀ {g₁} from rfl, cellLcmExp_insert, cellLcmExp_singleton,
      genExp_minimalMonomialGenEquivOfAntichain, genExp_minimalMonomialGenEquivOfAntichain,
      X, X, monomial_mul_monomial, mul_one]
    refine congrArg (fun γ ↦ monomial γ (1 : ℚ)) (Finsupp.ext fun v ↦ ?_)
    fin_cases v <;> simp
  · have hσ_eq : σ = insert g₁ {g₀} := Finset.pair_comm g₀ g₁
    rw [hσ_eq, cellIncidence_insert_of_notMem ord (Finset.notMem_singleton.mpr hg_ne.symm),
      Finset.filter_singleton, ite_eq_right (not_lt_of_gt hg_lt), Finset.card_empty, pow_zero]
  · rw [show σ = insert g₀ {g₁} from rfl,
      cellIncidence_insert_of_notMem ord (Finset.notMem_singleton.mpr hg_ne),
      Finset.filter_singleton, ite_eq_left hg_lt, Finset.card_singleton, pow_one]
end Witnesses

end MvPolynomial
