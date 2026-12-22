module

public import PaperLib.AlgebraicTopology.SimplicialComplex.OrientedHomology.Simplex
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Oriented Simplicial Chains

Order-free oriented `p`-chains of `K : AbstractSimplicialComplex ι`, elementary chains,
orientation choices, freeness and bases over `ℤ`, the universal mapping property out of
`K.OrientedChain p`, and chains carried by a subcomplex. Nothing in this module assumes a linear
order on `ι` or unneeded decidable equality on `ι`.

## Main declarations

* `AbstractSimplicialComplex.OrientedChain`: alternating finitely supported `ℤ`-valued functions
  on `K.OrientedSimplex p`, equipped with `AddCommGroup`, `Module ℤ`, and `OrientedChain.support`.
* `AbstractSimplicialComplex.OrientedChainInt`,
  `AbstractSimplicialComplex.orientedChainIntEquivNat`,
  `AbstractSimplicialComplex.subsingleton_orientedChainInt_of_neg`: `ℤ`-graded oriented chains
  vanishing in negative degrees and agreeing with `K.OrientedChain n` in degree `n : ℕ`.
* `AbstractSimplicialComplex.elementaryChain`: the elementary oriented `p`-chain supported on an
  oriented `p`-simplex and its opposite, with evaluation and opposite-sign identities.
* `AbstractSimplicialComplex.OrientationChoice`,
  `AbstractSimplicialComplex.nonempty_orientationChoice`,
  `AbstractSimplicialComplex.orientedChainEquivFinsupp`,
  `AbstractSimplicialComplex.orientedChainBasis`,
  `AbstractSimplicialComplex.instModuleFreeOrientedChain`,
  `AbstractSimplicialComplex.linearIndependent_elementaryChain_orientationChoice`,
  `AbstractSimplicialComplex.span_elementaryChain_orientationChoice`,
  `AbstractSimplicialComplex.eq_finsupp_sum_elementaryChain`,
  `AbstractSimplicialComplex.not_linearIndependent_elementaryChain_all`,
  `AbstractSimplicialComplex.OrientedChain.hom_ext_elementaryChain`: orientation choices, the
  canonical `ℤ`-basis and freeness of `K.OrientedChain p`, and linear dependence of all
  elementary chains together in degree `p ≥ 1`.
* `AbstractSimplicialComplex.OrientedChain.lift`,
  `AbstractSimplicialComplex.OrientedChain.liftLinearMap`,
  `AbstractSimplicialComplex.OrientedChain.existsUnique_lift`,
  `AbstractSimplicialComplex.OrientedChain.existsUnique_lift_of_opposite`: universal mapping
  property for alternating maps out of `K.OrientedSimplex p`.
* `AbstractSimplicialComplex.OrientedChain.IsCarriedBy`,
  `AbstractSimplicialComplex.carriedSubgroup`,
  `AbstractSimplicialComplex.includeSubcomplex`,
  `AbstractSimplicialComplex.includeSubcomplex_injective`,
  `AbstractSimplicialComplex.includeSubcomplex_range`: chains carried by a subcomplex and
  injective inclusion from a subcomplex identifying `L.OrientedChain p` with
  `K.carriedSubgroup L p`.
* `AbstractSimplicialComplex.elementaryChain_top_fin_three_edge_ne_zero`,
  `AbstractSimplicialComplex.not_linearIndependent_elementaryChain_top_fin_three_one`,
  `AbstractSimplicialComplex.not_isCarriedBy_bot_elementaryChain_top_fin_three_edge`,
  `AbstractSimplicialComplex.isCarriedBy_bot_zero_top_fin_three`: concrete sanity checks on
  `⊤ : AbstractSimplicialComplex (Fin 3)`.

## References

* Sanjay Mishra, *Simplicial Homology Groups*, arXiv:2511.03326 (2025) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace AbstractSimplicialComplex

universe u v

section OrientedChain

variable {ι : Type u}

/-- An oriented `p`-chain of an abstract simplicial complex `K`: an alternating, finitely
supported integer-valued function on `K.OrientedSimplex p`. -/
@[ext]
structure OrientedChain (K : AbstractSimplicialComplex ι) (p : ℕ) where
  /-- The coefficient assigned to each oriented `p`-simplex. -/
  toFun : K.OrientedSimplex p → ℤ
  /-- Oppositely oriented simplices receive negated coefficients. -/
  map_opposite' : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → toFun σ' = -toFun σ
  /-- Only finitely many oriented `p`-simplices carry nonzero coefficients. -/
  finite_support' : (Function.support toFun).Finite

namespace OrientedChain

section GroupStructure

variable {K : AbstractSimplicialComplex ι} {p : ℕ}

instance instFunLike : FunLike (K.OrientedChain p) (K.OrientedSimplex p) ℤ where
  coe c := c.toFun
  coe_injective _ _ h := OrientedChain.ext h

/-- Evaluating a constructed `OrientedChain` applies its underlying function. -/
@[simp, grind =]
theorem coe_mk (f : K.OrientedSimplex p → ℤ)
    (h₁ : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ)
    (h₂ : (Function.support f).Finite) (σ : K.OrientedSimplex p) :
    (⟨f, h₁, h₂⟩ : K.OrientedChain p) σ = f σ := rfl

/-- Evaluating `c.toFun` agrees with the function coercion `c`. -/
@[simp, grind =]
theorem toFun_apply (c : K.OrientedChain p) (σ : K.OrientedSimplex p) : c.toFun σ = c σ := rfl

/-- Two oriented chains are equal if and only if they agree on all oriented simplices. -/
theorem ext_apply {c₁ c₂ : K.OrientedChain p} (h : ∀ σ, c₁ σ = c₂ σ) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ h

/-- Oppositely oriented simplices receive opposite coefficients in any oriented chain. -/
theorem map_opposite (c : K.OrientedChain p) {σ σ' : K.OrientedSimplex p} (h : σ.IsOpposite σ') :
    c σ' = -c σ :=
  c.map_opposite' h

/-- For `1 ≤ p`, evaluating an oriented chain on `σ.opposite hp` negates its value on `σ`. -/
@[simp, grind =]
theorem map_opposite_eq_neg (c : K.OrientedChain p) (hp : 1 ≤ p) (σ : K.OrientedSimplex p) :
    c (σ.opposite hp) = -c σ :=
  c.map_opposite (OrientedSimplex.isOpposite_opposite hp σ)

/-- Every oriented chain has finite support on `K.OrientedSimplex p`. -/
@[simp]
theorem finite_support (c : K.OrientedChain p) : (Function.support c).Finite :=
  c.finite_support'

instance instZero : Zero (K.OrientedChain p) where
  zero := ⟨0, fun _ ↦ by simp, by simp⟩

instance instAdd : Add (K.OrientedChain p) where
  add c₁ c₂ :=
    ⟨fun σ ↦ c₁ σ + c₂ σ,
     fun h ↦ by rw [c₁.map_opposite h, c₂.map_opposite h]; ring,
     (c₁.finite_support.union c₂.finite_support).subset fun σ hσ ↦ by
       by_contra h
       simp only [Function.mem_support, Set.mem_union, not_or, not_ne_iff] at h hσ
       exact hσ (by rw [h.1, h.2]; rfl)⟩

instance instNeg : Neg (K.OrientedChain p) where
  neg c :=
    ⟨fun σ ↦ -c σ,
     fun h ↦ by rw [c.map_opposite h],
     c.finite_support.subset fun σ hσ ↦ by
       simp only [Function.mem_support, ne_eq, neg_eq_zero] at hσ ⊢
       exact hσ⟩

instance instSub : Sub (K.OrientedChain p) where
  sub c₁ c₂ :=
    ⟨fun σ ↦ c₁ σ - c₂ σ,
     fun h ↦ by rw [c₁.map_opposite h, c₂.map_opposite h]; ring,
     (c₁.finite_support.union c₂.finite_support).subset fun σ hσ ↦ by
       by_contra h
       simp only [Function.mem_support, Set.mem_union, not_or, not_ne_iff] at h hσ
       exact hσ (by rw [h.1, h.2]; rfl)⟩

instance instSMulNat : SMul ℕ (K.OrientedChain p) where
  smul n c :=
    ⟨fun σ ↦ n • c σ,
     fun h ↦ by rw [c.map_opposite h, smul_neg],
     c.finite_support.subset fun σ hσ ↦ by
       simp only [Function.mem_support, ne_eq, nsmul_eq_mul, mul_eq_zero] at hσ ⊢
       exact fun hc ↦ hσ (Or.inr hc)⟩

instance instSMulInt : SMul ℤ (K.OrientedChain p) where
  smul n c :=
    ⟨fun σ ↦ n • c σ,
     fun h ↦ by rw [c.map_opposite h, smul_neg],
     c.finite_support.subset fun σ hσ ↦ by
       simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero] at hσ ⊢
       exact fun hc ↦ hσ (Or.inr hc)⟩

instance instAddCommGroup : AddCommGroup (K.OrientedChain p) :=
  DFunLike.coe_injective.addCommGroup DFunLike.coe
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleInt : Module ℤ (K.OrientedChain p) := AddCommGroup.toIntModule _

/-- The zero oriented chain evaluates to `0` on every oriented simplex. -/
@[simp, grind =]
theorem zero_apply (σ : K.OrientedSimplex p) : (0 : K.OrientedChain p) σ = 0 := rfl

/-- Addition of oriented chains is pointwise on oriented simplices. -/
@[simp, grind =]
theorem add_apply (c₁ c₂ : K.OrientedChain p) (σ : K.OrientedSimplex p) :
    (c₁ + c₂) σ = c₁ σ + c₂ σ := rfl

/-- Negation of an oriented chain is pointwise on oriented simplices. -/
@[simp, grind =]
theorem neg_apply (c : K.OrientedChain p) (σ : K.OrientedSimplex p) : (-c) σ = -c σ := rfl

/-- Subtraction of oriented chains is pointwise on oriented simplices. -/
@[simp, grind =]
theorem sub_apply (c₁ c₂ : K.OrientedChain p) (σ : K.OrientedSimplex p) :
    (c₁ - c₂) σ = c₁ σ - c₂ σ := rfl

/-- Natural-number scalar multiplication of an oriented chain is pointwise. -/
@[simp, grind =]
theorem nsmul_apply (n : ℕ) (c : K.OrientedChain p) (σ : K.OrientedSimplex p) :
    (n • c) σ = n • c σ := rfl

/-- Integer scalar multiplication of an oriented chain is pointwise. -/
@[simp, grind =]
theorem zsmul_apply (n : ℤ) (c : K.OrientedChain p) (σ : K.OrientedSimplex p) :
    (n • c) σ = n • c σ := rfl

/-- Finite sums of oriented chains evaluate pointwise on oriented simplices. -/
@[simp, grind =]
theorem sum_apply {α : Type*} (s : Finset α) (f : α → K.OrientedChain p)
    (σ : K.OrientedSimplex p) :
    (∑ a ∈ s, f a) σ = ∑ a ∈ s, f a σ :=
  map_sum
    ({ toFun := fun c : K.OrientedChain p ↦ c σ
       map_zero' := rfl
       map_add' := fun _ _ ↦ rfl } : K.OrientedChain p →+ ℤ)
    f s

/-- The finite set of oriented `p`-simplices on which an oriented chain is nonzero. -/
noncomputable def support (c : K.OrientedChain p) : Finset (K.OrientedSimplex p) :=
  c.finite_support.toFinset

/-- Definitional equation for `OrientedChain.support`. -/
theorem support_def (c : K.OrientedChain p) : c.support = c.finite_support.toFinset := rfl

/-- An oriented simplex belongs to `c.support` if and only if `c σ ≠ 0`. -/
@[simp, grind =]
theorem mem_support_iff (c : K.OrientedChain p) (σ : K.OrientedSimplex p) :
    σ ∈ c.support ↔ c σ ≠ 0 := by
  simp [support_def]

end GroupStructure

end OrientedChain

/-- `ℤ`-graded oriented chains of `K`: `K.OrientedChain n` in non-negative degree `n : ℕ` and
`PUnit` in negative degrees. -/
def OrientedChainInt (K : AbstractSimplicialComplex ι) : ℤ → Type u
  | Int.ofNat n => K.OrientedChain n
  | Int.negSucc _ => PUnit.{u + 1}

instance instAddCommGroupOrientedChainInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    AddCommGroup (K.OrientedChainInt p) :=
  match p with
  | Int.ofNat n => (inferInstance : AddCommGroup (K.OrientedChain n))
  | Int.negSucc _ => (inferInstance : AddCommGroup PUnit.{u + 1})

instance instModuleIntOrientedChainInt (K : AbstractSimplicialComplex ι) (p : ℤ) :
    Module ℤ (K.OrientedChainInt p) := AddCommGroup.toIntModule _

/-- Canonical additive isomorphism identifying degree `n : ℕ` of `K.OrientedChainInt` with
`K.OrientedChain n`. -/
def orientedChainIntEquivNat (K : AbstractSimplicialComplex ι) (n : ℕ) :
    K.OrientedChainInt n ≃+ K.OrientedChain n where
  toFun c := c
  invFun c := c
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Evaluating `orientedChainIntEquivNat K n` returns the underlying oriented `n`-chain. -/
@[simp, grind =]
theorem orientedChainIntEquivNat_apply (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : K.OrientedChainInt n) :
    (K.orientedChainIntEquivNat n c : K.OrientedChain n) = c := rfl

/-- Evaluating `(orientedChainIntEquivNat K n).symm` embeds an oriented `n`-chain into degree
`n` of `K.OrientedChainInt`. -/
@[simp, grind =]
theorem orientedChainIntEquivNat_symm_apply (K : AbstractSimplicialComplex ι) (n : ℕ)
    (c : K.OrientedChain n) :
    ((K.orientedChainIntEquivNat n).symm c : K.OrientedChainInt n) = c := rfl

/-- In negative degrees, `K.OrientedChainInt p` is trivial (`Subsingleton`). -/
theorem subsingleton_orientedChainInt_of_neg {K : AbstractSimplicialComplex ι} {p : ℤ}
    (hp : p < 0) : Subsingleton (K.OrientedChainInt p) := by
  cases p with
  | ofNat n =>
    have hnn : (0 : ℤ) ≤ Int.ofNat n := Int.natCast_nonneg n
    omega
  | negSucc _ => exact (inferInstance : Subsingleton PUnit.{u + 1})

end OrientedChain

section ElementaryChain

variable {ι : Type u}

/-- The elementary oriented `p`-chain associated to an oriented `p`-simplex `σ`: `+1` on `σ`,
`-1` on its opposite orientation, and `0` elsewhere. -/
noncomputable def elementaryChain {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex p) : K.OrientedChain p where
  toFun τ :=
    @ite ℤ (τ = σ) (Classical.propDecidable _) 1
      (@ite ℤ (σ.IsOpposite τ) (Classical.propDecidable _) (-1) 0)
  map_opposite' {τ₁ τ₂} h := by
    classical
    by_cases h₁ : τ₁ = σ
    · subst h₁
      have hne : τ₂ ≠ τ₁ := h.2.symm
      rw [ite_eq_right hne, ite_eq_left h, ite_eq_left rfl]
    · by_cases hopp : σ.IsOpposite τ₁
      · have h₂ : τ₂ = σ := (hopp.symm.eq_of_isOpposite h).symm
        subst h₂
        rw [ite_eq_left rfl, ite_eq_right h₁, ite_eq_left hopp, neg_neg]
      · have h₂ : τ₂ ≠ σ := by
          intro heq
          subst heq
          exact hopp h.symm
        have hopp₂ : ¬ σ.IsOpposite τ₂ := by
          intro hσ₂
          exact h₁ (hσ₂.symm.eq_of_isOpposite h.symm).symm
        rw [ite_eq_right h₂, ite_eq_right hopp₂, ite_eq_right h₁, ite_eq_right hopp, neg_zero]
  finite_support' := by
    classical
    cases p with
    | zero =>
      refine (Set.finite_singleton σ).subset fun τ hτ ↦ ?_
      by_contra hne
      simp only [Function.mem_support, ne_eq, Set.mem_singleton_iff] at hτ hne
      have hnotopp : ¬ σ.IsOpposite τ := OrientedSimplex.not_isOpposite_zero σ τ
      rw [ite_eq_right hne, ite_eq_right hnotopp] at hτ
      exact hτ rfl
    | succ q =>
      have hp : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
      refine ((Set.finite_singleton (σ.opposite hp)).insert σ).subset fun τ hτ ↦ ?_
      by_contra hmem
      simp only [Function.mem_support, ne_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        not_or] at hτ hmem
      have hnotopp : ¬ σ.IsOpposite τ := fun hopp ↦
        hmem.2 ((OrientedSimplex.isOpposite_iff_eq_opposite hp σ τ).mp hopp)
      rw [ite_eq_right hmem.1, ite_eq_right hnotopp] at hτ
      exact hτ rfl

/-- Definitional evaluation formula for `elementaryChain`. -/
theorem elementaryChain_def {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ τ : K.OrientedSimplex p) :
    elementaryChain σ τ =
      @ite ℤ (τ = σ) (Classical.propDecidable _) 1
        (@ite ℤ (σ.IsOpposite τ) (Classical.propDecidable _) (-1) 0) := rfl

/-- Pointwise evaluation formula for `elementaryChain` with respect to any decidable instances. -/
theorem elementaryChain_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ τ : K.OrientedSimplex p) [Decidable (τ = σ)] [Decidable (σ.IsOpposite τ)] :
    elementaryChain σ τ = if τ = σ then 1 else if σ.IsOpposite τ then -1 else 0 := by
  rw [elementaryChain_def]
  by_cases h₁ : τ = σ
  · rw [ite_eq_left h₁, ite_eq_left h₁]
  · rw [ite_eq_right h₁, ite_eq_right h₁]
    by_cases h₂ : σ.IsOpposite τ
    · rw [ite_eq_left h₂, ite_eq_left h₂]
    · rw [ite_eq_right h₂, ite_eq_right h₂]

/-- An elementary chain evaluates to `1` on its defining oriented simplex. -/
@[simp, grind =]
theorem elementaryChain_apply_self {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex p) : elementaryChain σ σ = 1 := by
  rw [elementaryChain_def, ite_eq_left rfl]

/-- An elementary chain evaluates to `-1` on any oppositely oriented simplex. -/
theorem elementaryChain_apply_of_isOpposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} (h : σ.IsOpposite τ) : elementaryChain σ τ = -1 := by
  have hne : τ ≠ σ := h.2.symm
  rw [elementaryChain_def, ite_eq_right hne, ite_eq_left h]

/-- For `1 ≤ p`, `elementaryChain σ` evaluates to `-1` on `σ.opposite hp`. -/
@[grind =]
theorem elementaryChain_apply_opposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    (hp : 1 ≤ p) (σ : K.OrientedSimplex p) :
    elementaryChain σ (σ.opposite hp) = -1 :=
  elementaryChain_apply_of_isOpposite (OrientedSimplex.isOpposite_opposite hp σ)

/-- An elementary chain vanishes on any oriented simplex with a different underlying face. -/
theorem elementaryChain_apply_of_ne_face {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} (h : τ.face ≠ σ.face) : elementaryChain σ τ = 0 := by
  have hne : τ ≠ σ := fun heq ↦ h (congrArg OrientedSimplex.face heq)
  have hnotopp : ¬ σ.IsOpposite τ := fun hopp ↦ h hopp.1.symm
  rw [elementaryChain_def, ite_eq_right hne, ite_eq_right hnotopp]

/-- Reversing the orientation of an oriented simplex negates its elementary chain. -/
@[simp, grind =]
theorem elementaryChain_opposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    (hp : 1 ≤ p) (σ : K.OrientedSimplex p) :
    elementaryChain (σ.opposite hp) = -elementaryChain σ := by
  classical
  ext τ
  simp only [OrientedChain.toFun_apply, OrientedChain.neg_apply]
  by_cases hτ : τ = σ
  · subst hτ
    rw [elementaryChain_apply_self,
      elementaryChain_apply_of_isOpposite (OrientedSimplex.isOpposite_opposite hp τ).symm]
  · by_cases hopp : τ = σ.opposite hp
    · subst hopp
      rw [elementaryChain_apply_self, elementaryChain_apply_opposite hp σ, neg_neg]
    · have hnot₁ : ¬ (σ.opposite hp).IsOpposite τ := by
        rw [OrientedSimplex.isOpposite_iff_eq_opposite hp, OrientedSimplex.opposite_opposite]
        exact hτ
      have hnot₂ : ¬ σ.IsOpposite τ := by
        rw [OrientedSimplex.isOpposite_iff_eq_opposite hp]
        exact hopp
      rw [elementaryChain_apply, elementaryChain_apply,
        ite_eq_right hopp, ite_eq_right hnot₁, ite_eq_right hτ, ite_eq_right hnot₂, neg_zero]

/-- Two oppositely oriented simplices have negated elementary chains. -/
theorem elementaryChain_eq_neg_of_isOpposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    {σ τ : K.OrientedSimplex p} (h : σ.IsOpposite τ) :
    elementaryChain τ = -elementaryChain σ := by
  cases p with
  | zero => exact (OrientedSimplex.not_isOpposite_zero σ τ h).elim
  | succ q =>
    have hp : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
    rw [(OrientedSimplex.isOpposite_iff_eq_opposite hp σ τ).mp h]
    exact elementaryChain_opposite hp σ

/-- Every elementary oriented chain is nonzero. -/
theorem elementaryChain_ne_zero {K : AbstractSimplicialComplex ι} {p : ℕ}
    (σ : K.OrientedSimplex p) : elementaryChain σ ≠ 0 := by
  intro h
  have h1 : elementaryChain σ σ = (0 : K.OrientedChain p) σ := congrArg (fun c ↦ c σ) h
  simp at h1

/-- The sum of the elementary chains of an oriented simplex and its opposite is `0`. -/
theorem elementaryChain_add_opposite {K : AbstractSimplicialComplex ι} {p : ℕ}
    (hp : 1 ≤ p) (σ : K.OrientedSimplex p) :
    elementaryChain σ + elementaryChain (σ.opposite hp) = 0 := by
  rw [elementaryChain_opposite hp σ, add_neg_cancel]

end ElementaryChain

section BasisAndFreeness

variable {ι : Type u}

/-- A choice of orientation for every `p`-dimensional cell of `K`. -/
abbrev OrientationChoice (K : AbstractSimplicialComplex ι) (p : ℕ) : Type u :=
  ∀ c : K.RealizationCell p, SimplexOrientation c.val.val p

namespace OrientationChoice

/-- The oriented `p`-simplex attached to a `p`-cell `c` by an orientation choice `ω`. -/
def simplex {K : AbstractSimplicialComplex ι} {p : ℕ} (ω : K.OrientationChoice p)
    (c : K.RealizationCell p) : K.OrientedSimplex p :=
  ⟨c, ω c⟩

/-- Definitional equation for `OrientationChoice.simplex`. -/
theorem simplex_def {K : AbstractSimplicialComplex ι} {p : ℕ} (ω : K.OrientationChoice p)
    (c : K.RealizationCell p) : ω.simplex c = ⟨c, ω c⟩ := rfl

/-- The underlying cell of `ω.simplex c` is `c`. -/
@[simp, grind =]
theorem simplex_face {K : AbstractSimplicialComplex ι} {p : ℕ} (ω : K.OrientationChoice p)
    (c : K.RealizationCell p) : (ω.simplex c).face = c := rfl

/-- The orientation of `ω.simplex c` is `ω c`. -/
@[simp, grind =]
theorem simplex_orient {K : AbstractSimplicialComplex ι} {p : ℕ} (ω : K.OrientationChoice p)
    (c : K.RealizationCell p) : (ω.simplex c).orient = ω c := rfl

/-- Distinct `p`-cells yield distinct oriented `p`-simplices under an orientation choice. -/
theorem simplex_injective {K : AbstractSimplicialComplex ι} {p : ℕ} (ω : K.OrientationChoice p) :
    Function.Injective ω.simplex :=
  fun _ _ h ↦ congrArg OrientedSimplex.face h

end OrientationChoice

/-- Every simplicial complex admits an orientation choice in every dimension. -/
theorem nonempty_orientationChoice (K : AbstractSimplicialComplex ι) (p : ℕ) :
    Nonempty (K.OrientationChoice p) := by
  classical
  have hex : ∀ c : K.RealizationCell p, Nonempty (SimplexOrientation c.val.val p) := fun c ↦
    ⟨SimplexOrientation.mk (Fintype.equivFinOfCardEq (by simp [c.property])).symm⟩
  exact ⟨fun c ↦ Classical.choice (hex c)⟩

/-- Relative to an orientation choice `ω`, every oriented `p`-simplex either equals `ω.simplex`
of its underlying face or is opposite to it. -/
theorem eq_or_isOpposite_orientationChoice_simplex {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (σ : K.OrientedSimplex p) :
    σ = ω.simplex σ.face ∨ σ.IsOpposite (ω.simplex σ.face) := by
  obtain ⟨c, η⟩ := σ
  by_cases h : η = ω c
  · left
    simp [OrientationChoice.simplex_def, h]
  · right
    rw [OrientedSimplex.isOpposite_iff]
    refine ⟨rfl, fun heq ↦ h ?_⟩
    injection heq

private lemma orientedChainEquivFinsupp_sum_simplex {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (f : K.RealizationCell p →₀ ℤ) (d : K.RealizationCell p) :
    (f.sum (fun c' a ↦ a • elementaryChain (ω.simplex c'))) (ω.simplex d) = f d := by
  classical
  rw [Finsupp.sum, OrientedChain.sum_apply, Finset.sum_eq_single d]
  · simp
  · intro c' _ hc'
    have hface : (ω.simplex d).face ≠ (ω.simplex c').face := by
      simpa using hc'.symm
    simp [elementaryChain_apply_of_ne_face hface]
  · intro hd
    simp only [Finsupp.mem_support_iff, not_not] at hd
    simp [hd]

/-- An orientation choice `ω` induces a `ℤ`-linear isomorphism between `K.OrientedChain p` and
finitely supported `ℤ`-valued functions on `K.RealizationCell p`. -/
noncomputable def orientedChainEquivFinsupp {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) : K.OrientedChain p ≃ₗ[ℤ] (K.RealizationCell p →₀ ℤ) where
  toFun c :=
    Finsupp.ofSupportFinite (fun c' ↦ c (ω.simplex c'))
      (c.finite_support.preimage ω.simplex_injective.injOn)
  invFun f := f.sum (fun c' a ↦ a • elementaryChain (ω.simplex c'))
  left_inv c := by
    ext σ
    rw [OrientedChain.toFun_apply, OrientedChain.toFun_apply]
    let f : K.RealizationCell p →₀ ℤ :=
      Finsupp.ofSupportFinite (fun c' ↦ c (ω.simplex c'))
        (c.finite_support.preimage ω.simplex_injective.injOn)
    rcases eq_or_isOpposite_orientationChoice_simplex ω σ with h | h
    · rw [h]
      exact orientedChainEquivFinsupp_sum_simplex ω f σ.face
    · rw [(f.sum (fun c' a ↦ a • elementaryChain (ω.simplex c'))).map_opposite h.symm,
        c.map_opposite h.symm]
      exact congrArg Neg.neg (orientedChainEquivFinsupp_sum_simplex ω f σ.face)
  right_inv f := by
    ext d
    exact orientedChainEquivFinsupp_sum_simplex ω f d
  map_add' c₁ c₂ := by
    ext d
    rfl
  map_smul' a c := by
    ext d
    rfl

/-- Evaluating `orientedChainEquivFinsupp ω c` at a cell `d` returns `c (ω.simplex d)`. -/
@[simp, grind =]
theorem orientedChainEquivFinsupp_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (c : K.OrientedChain p) (d : K.RealizationCell p) :
    orientedChainEquivFinsupp ω c d = c (ω.simplex d) := rfl

/-- `orientedChainEquivFinsupp ω` sends the elementary chain `elementaryChain (ω.simplex d)` to
`Finsupp.single d 1`. -/
@[simp]
theorem orientedChainEquivFinsupp_elementaryChain_simplex {K : AbstractSimplicialComplex ι}
    {p : ℕ} (ω : K.OrientationChoice p) (d : K.RealizationCell p) :
    orientedChainEquivFinsupp ω (elementaryChain (ω.simplex d)) = Finsupp.single d 1 := by
  classical
  ext d'
  by_cases h : d' = d
  · subst h
    simp
  · have hface : (ω.simplex d').face ≠ (ω.simplex d).face := by simpa using h
    rw [orientedChainEquivFinsupp_apply, elementaryChain_apply_of_ne_face hface,
      Finsupp.single_eq_of_ne h]

/-- Evaluating `(orientedChainEquivFinsupp ω).symm` on `f` expands `f` as a finite sum of
elementary chains along `ω`. -/
theorem orientedChainEquivFinsupp_symm_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (f : K.RealizationCell p →₀ ℤ) :
    (orientedChainEquivFinsupp ω).symm f =
      f.sum (fun c a ↦ a • elementaryChain (ω.simplex c)) :=
  rfl

/-- `(orientedChainEquivFinsupp ω).symm` sends `Finsupp.single d a` to
`a • elementaryChain (ω.simplex d)`. -/
@[simp]
theorem orientedChainEquivFinsupp_symm_single {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (d : K.RealizationCell p) (a : ℤ) :
    (orientedChainEquivFinsupp ω).symm (Finsupp.single d a) =
      a • elementaryChain (ω.simplex d) := by
  classical
  rw [orientedChainEquivFinsupp_symm_apply,
    Finsupp.sum_single_index (h := fun c a ↦ a • elementaryChain (ω.simplex c)) (zero_smul ℤ _)]

/-- The `ℤ`-basis of `K.OrientedChain p` indexed by `K.RealizationCell p` determined by an
orientation choice `ω`. -/
noncomputable def orientedChainBasis {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) : Module.Basis (K.RealizationCell p) ℤ (K.OrientedChain p) :=
  Module.Basis.ofRepr (orientedChainEquivFinsupp ω)

/-- The `c`-th basis vector of `orientedChainBasis ω` is `elementaryChain (ω.simplex c)`. -/
@[simp]
theorem orientedChainBasis_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (c : K.RealizationCell p) :
    orientedChainBasis ω c = elementaryChain (ω.simplex c) := by
  classical
  change (orientedChainEquivFinsupp ω).symm (Finsupp.single c 1) = elementaryChain (ω.simplex c)
  rw [orientedChainEquivFinsupp_symm_single, one_smul]

/-- The `c`-th coordinate of `x` in `orientedChainBasis ω` is `x (ω.simplex c)`. -/
@[simp]
theorem orientedChainBasis_repr_apply {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (x : K.OrientedChain p) (c : K.RealizationCell p) :
    (orientedChainBasis ω).repr x c = x (ω.simplex c) := rfl

/-- `K.OrientedChain p` is a free `ℤ`-module for every complex `K` and degree `p`. -/
instance instModuleFreeOrientedChain (K : AbstractSimplicialComplex ι) (p : ℕ) :
    Module.Free ℤ (K.OrientedChain p) :=
  let ⟨ω⟩ := nonempty_orientationChoice K p
  Module.Free.of_basis (orientedChainBasis ω)

/-- The elementary chains selected by an orientation choice are `ℤ`-linearly independent. -/
theorem linearIndependent_elementaryChain_orientationChoice {K : AbstractSimplicialComplex ι}
    {p : ℕ} (ω : K.OrientationChoice p) :
    LinearIndependent ℤ (fun c : K.RealizationCell p ↦ elementaryChain (ω.simplex c)) := by
  have hfun : (fun c : K.RealizationCell p ↦ elementaryChain (ω.simplex c)) =
      orientedChainBasis ω := funext fun c ↦ (orientedChainBasis_apply ω c).symm
  rw [hfun]
  exact (orientedChainBasis ω).linearIndependent

/-- The elementary chains selected by an orientation choice span `K.OrientedChain p` over `ℤ`. -/
theorem span_elementaryChain_orientationChoice {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) :
    Submodule.span ℤ (Set.range fun c : K.RealizationCell p ↦ elementaryChain (ω.simplex c)) =
      ⊤ := by
  have hfun : (fun c : K.RealizationCell p ↦ elementaryChain (ω.simplex c)) =
      orientedChainBasis ω := funext fun c ↦ (orientedChainBasis_apply ω c).symm
  rw [hfun]
  exact (orientedChainBasis ω).span_eq

/-- Every oriented chain decomposes uniquely along an orientation choice `ω` as a finite sum of
elementary chains. -/
theorem eq_finsupp_sum_elementaryChain {K : AbstractSimplicialComplex ι} {p : ℕ}
    (ω : K.OrientationChoice p) (c : K.OrientedChain p) :
    c = (orientedChainEquivFinsupp ω c).sum (fun x a ↦ a • elementaryChain (ω.simplex x)) := by
  rw [← orientedChainEquivFinsupp_symm_apply ω (orientedChainEquivFinsupp ω c)]
  exact ((orientedChainEquivFinsupp ω).symm_apply_apply c).symm

/-- For `1 ≤ p`, if `K` has at least one oriented `p`-simplex, the full family of all elementary
chains on `K.OrientedSimplex p` is not `ℤ`-linearly independent. -/
theorem not_linearIndependent_elementaryChain_all {K : AbstractSimplicialComplex ι} {p : ℕ}
    (hp : 1 ≤ p) (σ : K.OrientedSimplex p) :
    ¬ LinearIndependent ℤ (elementaryChain (K := K) (p := p)) := by
  classical
  intro hli
  let f : K.OrientedSimplex p →₀ ℤ := Finsupp.single σ 1 + Finsupp.single (σ.opposite hp) 1
  have hf : Finsupp.linearCombination ℤ (elementaryChain (K := K) (p := p)) f = 0 := by
    simp only [f, map_add, Finsupp.linearCombination_single, one_smul]
    exact elementaryChain_add_opposite hp σ
  have hf0 : f = 0 := (linearIndependent_iff.mp hli) f hf
  have hval : f σ = 0 := congrArg (fun g : K.OrientedSimplex p →₀ ℤ ↦ g σ) hf0
  have hne : σ ≠ σ.opposite hp := (OrientedSimplex.opposite_ne_self hp σ).symm
  simp [f, Finsupp.single_eq_of_ne hne] at hval

/-- Two additive homomorphisms out of `K.OrientedChain p` agree if they agree on all elementary
chains. -/
theorem OrientedChain.hom_ext_elementaryChain {K : AbstractSimplicialComplex ι} {p : ℕ}
    {G : Type v} [AddCommGroup G] {φ ψ : K.OrientedChain p →+ G}
    (h : ∀ σ : K.OrientedSimplex p, φ (elementaryChain σ) = ψ (elementaryChain σ)) :
    φ = ψ := by
  ext c
  obtain ⟨ω⟩ := nonempty_orientationChoice K p
  conv_lhs => rw [eq_finsupp_sum_elementaryChain ω c]
  conv_rhs => rw [eq_finsupp_sum_elementaryChain ω c]
  simp only [Finsupp.sum, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [h (ω.simplex x)]

end BasisAndFreeness

section UniversalProperty

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {p : ℕ}
variable {G : Type v} [AddCommGroup G]

/-- Existence of an additive homomorphism out of `K.OrientedChain p` extending an alternating
map on `K.OrientedSimplex p`. -/
theorem OrientedChain.exists_lift (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ) :
    ∃ φ : K.OrientedChain p →+ G, ∀ σ : K.OrientedSimplex p, φ (elementaryChain σ) = f σ := by
  classical
  obtain ⟨ω⟩ := nonempty_orientationChoice K p
  let φ : K.OrientedChain p →+ G :=
    { toFun := fun c ↦ (orientedChainEquivFinsupp ω c).sum (fun x a ↦ a • f (ω.simplex x))
      map_zero' := by simp
      map_add' := fun c₁ c₂ ↦ by
        rw [map_add, Finsupp.sum_add_index' (h := fun x a ↦ a • f (ω.simplex x))
          (fun _ ↦ zero_smul ℤ _) (fun _ _ _ ↦ add_smul _ _ _)] }
  refine ⟨φ, fun σ ↦ ?_⟩
  rcases eq_or_isOpposite_orientationChoice_simplex ω σ with h | h
  · rw [h]
    change (orientedChainEquivFinsupp ω (elementaryChain (ω.simplex σ.face))).sum
        (fun x a ↦ a • f (ω.simplex x)) = f (ω.simplex σ.face)
    rw [orientedChainEquivFinsupp_elementaryChain_simplex,
      Finsupp.sum_single_index (h := fun x a ↦ a • f (ω.simplex x)) (zero_smul ℤ _), one_smul]
  · have helem : elementaryChain σ = -elementaryChain (ω.simplex σ.face) :=
      elementaryChain_eq_neg_of_isOpposite h.symm
    rw [helem, map_neg]
    change -(orientedChainEquivFinsupp ω (elementaryChain (ω.simplex σ.face))).sum
        (fun x a ↦ a • f (ω.simplex x)) = f σ
    rw [orientedChainEquivFinsupp_elementaryChain_simplex,
      Finsupp.sum_single_index (h := fun x a ↦ a • f (ω.simplex x)) (zero_smul ℤ _), one_smul]
    exact (hf h.symm).symm

/-- Universal property of `K.OrientedChain p` as an additive group: any map `f` on oriented
`p`-simplices satisfying `f σ' = -f σ` on opposite orientations extends to an additive homomorphism
`K.OrientedChain p →+ G`. -/
noncomputable def OrientedChain.lift (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ) :
    K.OrientedChain p →+ G :=
  Classical.choose (OrientedChain.exists_lift f hf)

/-- Evaluating `OrientedChain.lift f hf` on an elementary chain `elementaryChain σ` recovers
`f σ`. -/
@[simp]
theorem OrientedChain.lift_elementaryChain (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ)
    (σ : K.OrientedSimplex p) :
    OrientedChain.lift f hf (elementaryChain σ) = f σ :=
  Classical.choose_spec (OrientedChain.exists_lift f hf) σ

/-- For any `ω : K.OrientationChoice p`, `OrientedChain.lift f hf c` expands as a finite sum over
`orientedChainEquivFinsupp ω c`. -/
theorem OrientedChain.lift_eq_finsupp_sum (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ)
    (ω : K.OrientationChoice p) (c : K.OrientedChain p) :
    OrientedChain.lift f hf c =
      (orientedChainEquivFinsupp ω c).sum (fun x a ↦ a • f (ω.simplex x)) := by
  conv_lhs => rw [eq_finsupp_sum_elementaryChain ω c]
  simp only [Finsupp.sum, map_sum, map_zsmul, OrientedChain.lift_elementaryChain]

/-- `ℤ`-linear version of `OrientedChain.lift`. -/
noncomputable def OrientedChain.liftLinearMap (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ) :
    K.OrientedChain p →ₗ[ℤ] G :=
  (OrientedChain.lift f hf).toIntLinearMap

/-- Applying `OrientedChain.liftLinearMap f hf` coincides with `OrientedChain.lift f hf`. -/
@[simp]
theorem OrientedChain.liftLinearMap_apply (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ)
    (c : K.OrientedChain p) :
    OrientedChain.liftLinearMap f hf c = OrientedChain.lift f hf c := rfl

/-- Evaluating `OrientedChain.liftLinearMap f hf` on `elementaryChain σ` recovers `f σ`. -/
theorem OrientedChain.liftLinearMap_elementaryChain (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ)
    (σ : K.OrientedSimplex p) :
    OrientedChain.liftLinearMap f hf (elementaryChain σ) = f σ :=
  OrientedChain.lift_elementaryChain f hf σ

/-- Existence and uniqueness of the additive homomorphism extending an alternating simplex map on
`K.OrientedSimplex p`. -/
theorem OrientedChain.existsUnique_lift (f : K.OrientedSimplex p → G)
    (hf : ∀ {σ σ' : K.OrientedSimplex p}, σ.IsOpposite σ' → f σ' = -f σ) :
    ∃! φ : K.OrientedChain p →+ G, ∀ σ : K.OrientedSimplex p, φ (elementaryChain σ) = f σ :=
  ⟨OrientedChain.lift f hf, OrientedChain.lift_elementaryChain f hf,
   fun _ hφ ↦ OrientedChain.hom_ext_elementaryChain fun σ ↦
     (hφ σ).trans (OrientedChain.lift_elementaryChain f hf σ).symm⟩

/-- For `1 ≤ p`, existence and uniqueness of the additive homomorphism extending a map `f`
satisfying `f (σ.opposite hp) = -f σ`. -/
theorem OrientedChain.existsUnique_lift_of_opposite (hp : 1 ≤ p) (f : K.OrientedSimplex p → G)
    (hf : ∀ σ : K.OrientedSimplex p, f (σ.opposite hp) = -f σ) :
    ∃! φ : K.OrientedChain p →+ G, ∀ σ : K.OrientedSimplex p, φ (elementaryChain σ) = f σ :=
  OrientedChain.existsUnique_lift f fun {σ σ'} h ↦ by
    rw [(OrientedSimplex.isOpposite_iff_eq_opposite hp σ σ').mp h]
    exact hf σ

end UniversalProperty

section CarriedBy

variable {ι : Type u}

namespace OrientedChain

variable {K : AbstractSimplicialComplex ι} {p : ℕ}

/-- An oriented `p`-chain `c` of `K` is carried by `L` if `c` vanishes on every oriented
`p`-simplex whose underlying face does not belong to `L`. -/
def IsCarriedBy (L : AbstractSimplicialComplex ι) (c : K.OrientedChain p) : Prop :=
  ∀ σ : K.OrientedSimplex p, σ.face.val.val ∉ L → c σ = 0

/-- Definitional equation for `OrientedChain.IsCarriedBy`. -/
theorem isCarriedBy_def (L : AbstractSimplicialComplex ι) (c : K.OrientedChain p) :
    IsCarriedBy L c = (∀ σ : K.OrientedSimplex p, σ.face.val.val ∉ L → c σ = 0) := rfl

/-- Characterization of `OrientedChain.IsCarriedBy`. -/
theorem isCarriedBy_iff {L : AbstractSimplicialComplex ι} {c : K.OrientedChain p} :
    IsCarriedBy L c ↔ ∀ σ : K.OrientedSimplex p, σ.face.val.val ∉ L → c σ = 0 := Iff.rfl

/-- The zero chain is carried by every subcomplex `L`. -/
@[simp]
theorem isCarriedBy_zero (L : AbstractSimplicialComplex ι) :
    IsCarriedBy L (0 : K.OrientedChain p) :=
  fun _ _ ↦ rfl

/-- The sum of two chains carried by `L` is carried by `L`. -/
theorem isCarriedBy_add {L : AbstractSimplicialComplex ι} {c₁ c₂ : K.OrientedChain p}
    (h₁ : IsCarriedBy L c₁) (h₂ : IsCarriedBy L c₂) : IsCarriedBy L (c₁ + c₂) :=
  fun σ hσ ↦ by simp [h₁ σ hσ, h₂ σ hσ]

/-- The negation of a chain carried by `L` is carried by `L`. -/
theorem isCarriedBy_neg {L : AbstractSimplicialComplex ι} {c : K.OrientedChain p}
    (hc : IsCarriedBy L c) : IsCarriedBy L (-c) :=
  fun σ hσ ↦ by simp [hc σ hσ]

/-- The difference of two chains carried by `L` is carried by `L`. -/
theorem isCarriedBy_sub {L : AbstractSimplicialComplex ι} {c₁ c₂ : K.OrientedChain p}
    (h₁ : IsCarriedBy L c₁) (h₂ : IsCarriedBy L c₂) : IsCarriedBy L (c₁ - c₂) :=
  fun σ hσ ↦ by simp [h₁ σ hσ, h₂ σ hσ]

/-- An integer scalar multiple of a chain carried by `L` is carried by `L`. -/
theorem isCarriedBy_zsmul {L : AbstractSimplicialComplex ι} (n : ℤ) {c : K.OrientedChain p}
    (hc : IsCarriedBy L c) : IsCarriedBy L (n • c) :=
  fun σ hσ ↦ by simp [hc σ hσ]

/-- An elementary chain `elementaryChain σ` is carried by `L` if and only if the underlying face
of `σ` belongs to `L`. -/
@[simp]
theorem isCarriedBy_elementaryChain_iff (L : AbstractSimplicialComplex ι)
    (σ : K.OrientedSimplex p) :
    IsCarriedBy L (elementaryChain σ) ↔ σ.face.val.val ∈ L := by
  constructor
  · intro h
    by_contra hmem
    have h0 : elementaryChain σ σ = 0 := h σ hmem
    simp at h0
  · intro hσ τ hτ
    have hne : τ.face ≠ σ.face := fun heq ↦ hτ (heq ▸ hσ)
    exact elementaryChain_apply_of_ne_face hne

end OrientedChain

/-- The additive subgroup of oriented `p`-chains of `K` carried by `L`. -/
def carriedSubgroup (K L : AbstractSimplicialComplex ι) (p : ℕ) :
    AddSubgroup (K.OrientedChain p) where
  carrier := {c | OrientedChain.IsCarriedBy L c}
  zero_mem' := OrientedChain.isCarriedBy_zero L
  add_mem' := OrientedChain.isCarriedBy_add
  neg_mem' := OrientedChain.isCarriedBy_neg

/-- An oriented `p`-chain of `K` belongs to `K.carriedSubgroup L p` if and only if it is carried
by `L`. -/
@[simp, grind =]
theorem mem_carriedSubgroup_iff (K L : AbstractSimplicialComplex ι) (p : ℕ)
    (c : K.OrientedChain p) :
    c ∈ K.carriedSubgroup L p ↔ OrientedChain.IsCarriedBy L c := Iff.rfl

private def subcomplexSimplex {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) {p : ℕ}
    (σ : L.OrientedSimplex p) : K.OrientedSimplex p :=
  ⟨⟨⟨σ.face.val.val, hLK σ.face.val.property⟩, σ.face.property⟩, σ.orient⟩

private lemma subcomplexSimplex_injective {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} : Function.Injective (subcomplexSimplex hLK (p := p)) := by
  intro ⟨⟨⟨s₁, hs₁⟩, hc₁⟩, ω₁⟩ ⟨⟨⟨s₂, hs₂⟩, hc₂⟩, ω₂⟩ h
  have hs : s₁ = s₂ := congrArg (fun σ ↦ σ.face.val.val) h
  subst hs
  have horient : ω₁ = ω₂ := by
    have heq : (⟨⟨⟨s₁, hLK hs₁⟩, hc₁⟩, ω₁⟩ : K.OrientedSimplex p) =
        ⟨⟨⟨s₁, hLK hs₂⟩, hc₂⟩, ω₂⟩ := h
    injection heq
  subst horient
  rfl

private lemma isOpposite_subcomplexSimplex_iff {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (σ₁ σ₂ : L.OrientedSimplex p) :
    (subcomplexSimplex hLK σ₁).IsOpposite (subcomplexSimplex hLK σ₂) ↔ σ₁.IsOpposite σ₂ := by
  rw [OrientedSimplex.isOpposite_iff, OrientedSimplex.isOpposite_iff]
  constructor
  · rintro ⟨hface, hne⟩
    refine ⟨RealizationCell.ext (congrArg (fun c ↦ c.val.val) hface), fun h ↦ hne ?_⟩
    subst h
    rfl
  · rintro ⟨hface, hne⟩
    refine ⟨RealizationCell.ext (congrArg (fun c ↦ c.val.val) hface), fun h ↦ hne ?_⟩
    exact subcomplexSimplex_injective hLK h

/-- Inclusion of oriented `p`-chains from a subcomplex `L ≤ K` into `K`. -/
noncomputable def includeSubcomplex {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) (p : ℕ) :
    L.OrientedChain p →+ K.OrientedChain p where
  toFun c :=
    { toFun := fun τ ↦
        @dite ℤ (τ.face.val.val ∈ L) (Classical.propDecidable _)
          (fun h ↦ c ⟨⟨⟨τ.face.val.val, h⟩, τ.face.property⟩, τ.orient⟩) (fun _ ↦ 0)
      map_opposite' := fun {τ₁ τ₂} h ↦ by
        classical
        have hface : τ₁.face.val.val = τ₂.face.val.val := congrArg (fun d ↦ d.val.val) h.1
        by_cases h₁ : τ₁.face.val.val ∈ L
        · have h₂ : τ₂.face.val.val ∈ L := hface ▸ h₁
          let σ₁ : L.OrientedSimplex p := ⟨⟨⟨τ₁.face.val.val, h₁⟩, τ₁.face.property⟩, τ₁.orient⟩
          let σ₂ : L.OrientedSimplex p := ⟨⟨⟨τ₂.face.val.val, h₂⟩, τ₂.face.property⟩, τ₂.orient⟩
          have hopp : σ₁.IsOpposite σ₂ := by
            rw [← isOpposite_subcomplexSimplex_iff hLK]
            exact h
          rw [dite_eq_left h₂, dite_eq_left h₁]
          exact c.map_opposite hopp
        · have h₂ : τ₂.face.val.val ∉ L := fun hm ↦ h₁ (hface ▸ hm)
          rw [dite_eq_right h₂, dite_eq_right h₁, neg_zero]
      finite_support' := by
        classical
        refine (c.finite_support.image
          (fun σ : L.OrientedSimplex p ↦
            (⟨⟨⟨σ.face.val.val, hLK σ.face.val.property⟩, σ.face.property⟩, σ.orient⟩ :
              K.OrientedSimplex p))).subset fun τ hτ ↦ ?_
        simp only [Function.mem_support, ne_eq] at hτ
        by_cases hmem : τ.face.val.val ∈ L
        · rw [dite_eq_left hmem] at hτ
          exact ⟨⟨⟨⟨τ.face.val.val, hmem⟩, τ.face.property⟩, τ.orient⟩, hτ, rfl⟩
        · rw [dite_eq_right hmem] at hτ
          exact (hτ rfl).elim }
  map_zero' := by
    ext τ
    change (@dite ℤ (τ.face.val.val ∈ L) (Classical.propDecidable _) _ (fun _ ↦ 0)) = 0
    by_cases h : τ.face.val.val ∈ L
    · rw [dite_eq_left h]; rfl
    · rw [dite_eq_right h]
  map_add' c₁ c₂ := by
    ext τ
    change (@dite ℤ (τ.face.val.val ∈ L) (Classical.propDecidable _) _ (fun _ ↦ 0)) =
      (@dite ℤ (τ.face.val.val ∈ L) (Classical.propDecidable _) _ (fun _ ↦ 0)) +
        (@dite ℤ (τ.face.val.val ∈ L) (Classical.propDecidable _) _ (fun _ ↦ 0))
    by_cases h : τ.face.val.val ∈ L
    · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]; rfl
    · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, add_zero]

/-- Evaluating `includeSubcomplex hLK p c` on a simplex `τ` belonging to `L`. -/
theorem includeSubcomplex_apply_of_mem {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (c : L.OrientedChain p) {τ : K.OrientedSimplex p} (h : τ.face.val.val ∈ L) :
    includeSubcomplex hLK p c τ = c ⟨⟨⟨τ.face.val.val, h⟩, τ.face.property⟩, τ.orient⟩ := by
  change (@dite ℤ (τ.face.val.val ∈ L) (Classical.propDecidable _) _ (fun _ ↦ 0)) = _
  rw [dite_eq_left h]

/-- Evaluating `includeSubcomplex hLK p c` on a simplex `τ` not belonging to `L` gives `0`. -/
theorem includeSubcomplex_apply_of_notMem {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (c : L.OrientedChain p) {τ : K.OrientedSimplex p} (h : τ.face.val.val ∉ L) :
    includeSubcomplex hLK p c τ = 0 := by
  change (@dite ℤ (τ.face.val.val ∈ L) (Classical.propDecidable _) _ (fun _ ↦ 0)) = 0
  rw [dite_eq_right h]

/-- Inclusion from a subcomplex sends elementary chains to elementary chains. -/
@[simp]
theorem includeSubcomplex_elementaryChain {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K)
    {p : ℕ} (σ : L.OrientedSimplex p) :
    includeSubcomplex hLK p (elementaryChain σ) =
      elementaryChain ⟨⟨⟨σ.face.val.val, hLK σ.face.val.property⟩, σ.face.property⟩, σ.orient⟩ := by
  classical
  ext τ
  simp only [OrientedChain.toFun_apply]
  by_cases hτ : τ.face.val.val ∈ L
  · rw [includeSubcomplex_apply_of_mem hLK _ hτ]
    let τ' : L.OrientedSimplex p := ⟨⟨⟨τ.face.val.val, hτ⟩, τ.face.property⟩, τ.orient⟩
    have hτeq : τ = subcomplexSimplex hLK τ' := by cases τ; rfl
    rw [elementaryChain_apply, elementaryChain_apply]
    have heq : τ' = σ ↔ τ = subcomplexSimplex hLK σ := by
      rw [hτeq]
      exact (subcomplexSimplex_injective hLK).eq_iff.symm
    have hopp : σ.IsOpposite τ' ↔ (subcomplexSimplex hLK σ).IsOpposite τ := by
      rw [hτeq]
      exact (isOpposite_subcomplexSimplex_iff hLK σ τ').symm
    change (if τ' = σ then (1 : ℤ) else if σ.IsOpposite τ' then -1 else 0) =
      if τ = subcomplexSimplex hLK σ then 1 else
        if (subcomplexSimplex hLK σ).IsOpposite τ then -1 else 0
    by_cases h₁ : τ' = σ
    · rw [ite_eq_left h₁, ite_eq_left (heq.mp h₁)]
    · rw [ite_eq_right h₁, ite_eq_right (mt heq.mpr h₁)]
      by_cases h₂ : σ.IsOpposite τ'
      · rw [ite_eq_left h₂, ite_eq_left (hopp.mp h₂)]
      · rw [ite_eq_right h₂, ite_eq_right (mt hopp.mpr h₂)]
  · rw [includeSubcomplex_apply_of_notMem hLK _ hτ]
    have hne : τ.face ≠ (subcomplexSimplex hLK σ).face := fun heq ↦
      hτ (by
        simpa [subcomplexSimplex] using
          congrArg (fun d ↦ d.val.val) heq |>.symm ▸ σ.face.val.property)
    exact (elementaryChain_apply_of_ne_face hne).symm

/-- Inclusion of oriented chains from a subcomplex `L ≤ K` is injective. -/
theorem includeSubcomplex_injective {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) (p : ℕ) :
    Function.Injective (includeSubcomplex hLK p) := by
  intro c₁ c₂ h
  ext σ
  have hval := congrArg (fun c : K.OrientedChain p ↦ c (subcomplexSimplex hLK σ)) h
  have hmem : (subcomplexSimplex hLK σ).face.val.val ∈ L := σ.face.val.property
  rw [includeSubcomplex_apply_of_mem hLK c₁ hmem,
    includeSubcomplex_apply_of_mem hLK c₂ hmem] at hval
  exact hval

/-- The range of `includeSubcomplex hLK p` equals `K.carriedSubgroup L p`. -/
theorem includeSubcomplex_range {L K : AbstractSimplicialComplex ι} (hLK : L ≤ K) (p : ℕ) :
    (includeSubcomplex hLK p).range = K.carriedSubgroup L p := by
  ext d
  rw [AddMonoidHom.mem_range, mem_carriedSubgroup_iff]
  constructor
  · rintro ⟨c, rfl⟩ τ hτ
    exact includeSubcomplex_apply_of_notMem hLK c hτ
  · intro hd
    refine ⟨⟨fun σ ↦ d (subcomplexSimplex hLK σ), ?_, ?_⟩, ?_⟩
    · intro σ₁ σ₂ h
      exact d.map_opposite ((isOpposite_subcomplexSimplex_iff hLK σ₁ σ₂).mpr h)
    · exact d.finite_support.preimage (subcomplexSimplex_injective hLK).injOn
    · ext τ
      simp only [OrientedChain.toFun_apply]
      by_cases hτ : τ.face.val.val ∈ L
      · rw [includeSubcomplex_apply_of_mem hLK _ hτ]
        rfl
      · rw [includeSubcomplex_apply_of_notMem hLK _ hτ]
        exact (hd τ hτ).symm

end CarriedBy

section SanityChecks

/-- Concrete nonvanishing witness: the elementary `1`-chain of the edge `{0, 1}` in
`⊤ : AbstractSimplicialComplex (Fin 3)` is nonzero. -/
theorem elementaryChain_top_fin_three_edge_ne_zero :
    elementaryChain
      (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
        (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE_injective _)
        (Finset.univ_nonempty.image _)) ≠ 0 :=
  elementaryChain_ne_zero _

/-- Concrete linear-dependence witness: the full family of elementary `1`-chains on
`⊤ : AbstractSimplicialComplex (Fin 3)` is not `ℤ`-linearly independent. -/
theorem not_linearIndependent_elementaryChain_top_fin_three_one :
    ¬ LinearIndependent ℤ
      (elementaryChain (K := (⊤ : AbstractSimplicialComplex (Fin 3))) (p := 1)) :=
  not_linearIndependent_elementaryChain_all (le_refl 1)
    (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
      (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE_injective _)
      (Finset.univ_nonempty.image _))

/-- Negative carry check: the elementary `1`-chain of `{0, 1}` in
`⊤ : AbstractSimplicialComplex (Fin 3)` is not carried by `⊥`. -/
theorem not_isCarriedBy_bot_elementaryChain_top_fin_three_edge :
    ¬ OrientedChain.IsCarriedBy (⊥ : AbstractSimplicialComplex (Fin 3))
      (elementaryChain
        (OrientedSimplex.ofTuple (⊤ : AbstractSimplicialComplex (Fin 3))
          (Fin.castLE (by decide : 2 ≤ 3)) (Fin.castLE_injective _)
          (Finset.univ_nonempty.image _))) := by
  rw [OrientedChain.isCarriedBy_elementaryChain_iff, OrientedSimplex.ofTuple_face,
    TauCeti.AbstractSimplicialComplex.mem_bot]
  rintro ⟨v, hv⟩
  have hcard := congrArg Finset.card hv
  rw [Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_univ,
    Fintype.card_fin, Finset.card_singleton] at hcard
  omega

/-- Positive carry check: the zero `1`-chain of `⊤ : AbstractSimplicialComplex (Fin 3)` is
carried by `⊥ : AbstractSimplicialComplex (Fin 3)`. -/
theorem isCarriedBy_bot_zero_top_fin_three :
    OrientedChain.IsCarriedBy (⊥ : AbstractSimplicialComplex (Fin 3))
      (0 : (⊤ : AbstractSimplicialComplex (Fin 3)).OrientedChain 1) :=
  OrientedChain.isCarriedBy_zero _

end SanityChecks

end AbstractSimplicialComplex

