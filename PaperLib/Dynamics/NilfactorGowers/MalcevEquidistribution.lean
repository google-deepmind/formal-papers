module

public import PaperLib.Dynamics.NilfactorGowers.Pronilsystem
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.RingTheory.Binomial
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Basic
import TauCeti.Geometry.Lie.Subgroup.Commutative

/-!
# Adapted Malcev Bases, Horizontal Characters, and the Euclidean Torus Model

Under standard Lean axioms, quantitative nilmanifold coordinate infrastructure built directly on
`TauCeti`'s
`LeftInvariantDerivation (𝓡 d) G` and `lieExp`, together with Mathlib's
`Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)`: adapted Malcev bases, complexity
bounds, horizontal characters and Malcev moduli, binomial phase polynomials and smoothness norms,
equidistribution predicates, and the canonical Euclidean torus model $\mathbb{R}^d/\mathbb{Z}^d$.

## Main declarations

* `QuotientGroup.malcevTailSpan`, `QuotientGroup.malcevCoordInv`,
  `QuotientGroup.IsAdaptedMalcevBasis`, `QuotientGroup.malcevIntEquiv`,
  `QuotientGroup.HasMalcevComplexityAtMost`.
* `QuotientGroup.IsHorizontalCharacter`, `QuotientGroup.IsMalcevCharFreq`,
  `QuotientGroup.malcevCharModulus`, `QuotientGroup.exists_int_eq_mk_of_continuous_addCircle`,
  `QuotientGroup.exists_isMalcevCharFreq_of_isHorizontalCharacter`,
  `QuotientGroup.eq_of_isMalcevCharFreq`, `QuotientGroup.malcevCharModulus_pos_iff`.
* `AddCircle.iterFwdDiff`, `AddCircle.binomPoly`, `AddCircle.smoothnessNorm`,
  `AddCircle.smoothnessNorm_binomPoly`, `AddCircle.IsIrrational`,
  `AddCircle.isIrrational_mk_iff`, `AddCircle.dirichlet_approx`.
* `QuotientGroup.IsQuantitativelyEquidistributed`, `QuotientGroup.IsQualitativelyEquidistributed`,
  `Group.IsSmoothPolySeq`, `Group.IsPeriodicPolySeq`.
* `QuotientGroup.euclideanIntLattice`, `QuotientGroup.euclideanTorusHaar`,
  `QuotientGroup.euclideanMalcevBasis`, `QuotientGroup.euclideanHorizChar`,
  `QuotientGroup.euclideanBinomPoly`, `QuotientGroup.isAdaptedMalcevBasis_euclideanTorus`,
  `QuotientGroup.hasMalcevComplexityAtMost_euclideanTorus`,
  `QuotientGroup.isHorizontalCharacter_euclideanIntLattice_iff`,
  `QuotientGroup.malcevCharModulus_euclideanHorizChar`,
  `QuotientGroup.isPolySeq_euclideanBinomPoly`,
  `QuotientGroup.euclideanHorizChar_comp_euclideanBinomPoly`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Topology

/-! ### Section 1: Malcev Coordinates of the Second Kind and Adapted Malcev Bases -/

namespace QuotientGroup

section MalcevTailSpan
variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [ContMDiffMul (𝓡 d) ∞ G]

/-- Tail real linear span $\mathfrak{h}_j = \mathrm{span}_{\mathbb{R}}\{X_r : j \le r\}$ of an
ordered basis $\mathcal{X}$ of `LeftInvariantDerivation (𝓡 d) G`. -/
noncomputable def malcevTailSpan
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (j : ℕ) :
    Submodule ℝ (LeftInvariantDerivation (𝓡 d) G) :=
  Submodule.span ℝ {v | ∃ r : Fin d, j ≤ r.val ∧ v = X r}

lemma malcevTailSpan_def
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (j : ℕ) :
    malcevTailSpan X j = Submodule.span ℝ {v | ∃ r : Fin d, j ≤ r.val ∧ v = X r} := rfl

@[simp, grind =] theorem malcevTailSpan_self
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) :
    malcevTailSpan X d = ⊥ := by
  rw [malcevTailSpan_def, Submodule.span_eq_bot]; rintro _ ⟨r, hr, rfl⟩; omega

/-- Every basis vector $X_r$ with $j \le r$ lies in `malcevTailSpan X j`. -/
theorem basis_mem_malcevTailSpan
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    {j : ℕ} {r : Fin d} (hj : j ≤ r.val) : X r ∈ malcevTailSpan X j :=
  Submodule.subset_span ⟨r, hj, rfl⟩

@[simp, grind =] theorem malcevTailSpan_zero
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) :
    malcevTailSpan X 0 = ⊤ := by
  rw [malcevTailSpan_def, eq_top_iff, ← X.span_eq]
  exact Submodule.span_mono fun _ ⟨r, hr⟩ ↦ ⟨r, Nat.zero_le _, hr.symm⟩

end MalcevTailSpan

section MalcevCoordInv
variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [T2Space G]

/-- Inverse Malcev coordinate map of the second kind
$\psi_{\mathcal{X}}^{-1}(t_1, \dots, t_d) = \exp(t_1 X_1)\cdots \exp(t_d X_d)$ on $G$. -/
noncomputable def malcevCoordInv
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (t : Fin d → ℝ) : G :=
  (List.ofFn fun r : Fin d ↦ lieExp (I := 𝓡 d) (t r • X r)).prod

lemma malcevCoordInv_def
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (t : Fin d → ℝ) :
    malcevCoordInv X t =
      (List.ofFn fun r : Fin d ↦ lieExp (I := 𝓡 d) (t r • X r)).prod := rfl

@[simp, grind =] theorem malcevCoordInv_zero
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) :
    malcevCoordInv X 0 = 1 := by simp [malcevCoordInv_def]

private lemma list_prod_ofFn_eq_single {M : Type*} [Monoid M] :
    ∀ {n : ℕ} (r : Fin n) (f : Fin n → M), (∀ j ≠ r, f j = 1) → (List.ofFn f).prod = f r
  | 0, r, _, _ => Fin.elim0 r
  | n + 1, r, f, hf => by
    revert hf; refine Fin.cases (fun hf ↦ ?_) (fun i hf ↦ ?_) r
    · rw [List.ofFn_succ, List.prod_cons,
        show List.ofFn (fun i : Fin n ↦ f i.succ) = List.replicate n 1 from
          List.ext_get (by simp) fun _ _ _ ↦ by simp [hf _ (Fin.succ_ne_zero _)],
        List.prod_replicate, one_pow, mul_one]
    · rw [List.ofFn_succ, List.prod_cons, hf 0 (Fin.succ_ne_zero i).symm, one_mul]
      exact list_prod_ofFn_eq_single i (fun j ↦ f j.succ) fun j hj ↦
        hf j.succ (Fin.succ_inj.not.mpr hj)

/-- Evaluating `malcevCoordInv X` on a single coordinate vector yields $\exp(t X_r)$. -/
theorem malcevCoordInv_single
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (r : Fin d) (t : ℝ) :
    malcevCoordInv X (Pi.single r t) = lieExp (I := 𝓡 d) (t • X r) := by
  classical
  rw [malcevCoordInv_def, list_prod_ofFn_eq_single r _ fun _ hj ↦ by
    simp [Pi.single_eq_of_ne hj]]; simp

end MalcevCoordInv

section AdaptedMalcevBasis
variable {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]

/-- An ordered basis $\mathcal{X} = (X_1, \dots, X_d)$ of `LeftInvariantDerivation (𝓡 d) G` is an
**adapted Malcev basis** for a filtered $s$-step nilmanifold $(G/\Gamma, F)$ if $G$ is connected
and simply connected, $F$ is a closed degree-$s$ filtration adapted to the ideal tower
$\mathfrak{h}_{d - d_i}$, $\Gamma$ is a nilmanifold lattice meeting each $F_i$ in a uniform
lattice, $\exp$ and $\psi_{\mathcal{X}}^{-1}$ are bijective with
$\Gamma = \psi_{\mathcal{X}}^{-1}(\mathbb{Z}^d)$, and the metric on $G$ is right-invariant and
$1$-Lipschitz along every basis one-parameter subgroup. -/
def IsAdaptedMalcevBasis (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G)
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) : Prop :=
  1 ≤ s ∧ 1 ≤ d ∧ ConnectedSpace G ∧ SimplyConnectedSpace G ∧
    Group.IsFiltration F ∧ Group.HasFiltrationDegree F s ∧ (∀ i, IsClosed (F i : Set G)) ∧
    Γ.IsNilmanifoldLattice s ∧ (∀ i ≤ s,
      PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (Γ.subgroupOf (F i))) ∧
    LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
      (LeftInvariantDerivation (𝓡 d) G) ∧
    (∀ j ≤ d, ∀ U V : LeftInvariantDerivation (𝓡 d) G,
      V ∈ malcevTailSpan X j → ⁅U, V⁆ ∈ malcevTailSpan X j) ∧
    (∀ i ≤ s + 1, ∃ d_i ≤ d,
      (F i : Set G) = lieExp (I := 𝓡 d) '' (malcevTailSpan X (d - d_i) : Set _)) ∧
    Function.Bijective (lieExp (I := 𝓡 d) (G := G)) ∧ Function.Bijective (malcevCoordInv X) ∧
    (Γ : Set G) =
      malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ)) ∧
    (∀ x y z : G, dist (x * z) (y * z) = dist x y) ∧
    (∀ (r : Fin d) (a b : ℝ),
      dist (lieExp (I := 𝓡 d) (a • X r)) (lieExp (I := 𝓡 d) (b • X r)) ≤ |a - b|)

@[simp, grind =] theorem isAdaptedMalcevBasis_iff (s : ℕ) (F : ℕ → Subgroup G)
    (Γ : Subgroup G) (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) :
    IsAdaptedMalcevBasis s F Γ X ↔
      1 ≤ s ∧ 1 ≤ d ∧ ConnectedSpace G ∧ SimplyConnectedSpace G ∧
        Group.IsFiltration F ∧ Group.HasFiltrationDegree F s ∧
        (∀ i, IsClosed (F i : Set G)) ∧ Γ.IsNilmanifoldLattice s ∧
        (∀ i ≤ s, PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
          (Γ.subgroupOf (F i))) ∧
        LieModule.IsNilpotent (LeftInvariantDerivation (𝓡 d) G)
          (LeftInvariantDerivation (𝓡 d) G) ∧
        (∀ j ≤ d, ∀ U V : LeftInvariantDerivation (𝓡 d) G,
          V ∈ malcevTailSpan X j → ⁅U, V⁆ ∈ malcevTailSpan X j) ∧
        (∀ i ≤ s + 1, ∃ d_i ≤ d,
          (F i : Set G) = lieExp (I := 𝓡 d) '' (malcevTailSpan X (d - d_i) : Set _)) ∧
        Function.Bijective (lieExp (I := 𝓡 d) (G := G)) ∧
        Function.Bijective (malcevCoordInv X) ∧
        (Γ : Set G) =
          malcevCoordInv X '' Set.range (fun k : Fin d → ℤ ↦ fun r ↦ (k r : ℝ)) ∧
        (∀ x y z : G, dist (x * z) (y * z) = dist x y) ∧
        (∀ (r : Fin d) (a b : ℝ),
          dist (lieExp (I := 𝓡 d) (a • X r)) (lieExp (I := 𝓡 d) (b • X r)) ≤ |a - b|) :=
  Iff.rfl

/-- Canonical lattice bijection $\psi_{\mathcal{X}}^{-1}|_{\mathbb{Z}^d} : (\mathrm{Fin}\,d \to
\mathbb{Z}) \simeq \Gamma$ induced by an adapted Malcev basis. -/
noncomputable def malcevIntEquiv {s : ℕ} {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) : (Fin d → ℤ) ≃ Γ :=
  Equiv.ofBijective
    (fun k ↦ ⟨malcevCoordInv X (fun r ↦ (k r : ℝ)), by
      rw [← SetLike.mem_coe, hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨_, ⟨k, rfl⟩, rfl⟩⟩)
    ⟨fun _ _ h ↦ funext fun r ↦
      Int.cast_injective (congrFun (hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (congrArg Subtype.val h)) r),
    fun γ ↦ by
      have hm : (γ : G) ∈ (Γ : Set G) := γ.property
      rw [hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at hm
      obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hm; exact ⟨k, Subtype.ext hk⟩⟩

@[simp, grind =] theorem malcevIntEquiv_apply_coe {s : ℕ} {F : ℕ → Subgroup G}
    {Γ : Subgroup G} {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) (k : Fin d → ℤ) :
    ((malcevIntEquiv hX k : Γ) : G) = malcevCoordInv X (fun r ↦ (k r : ℝ)) := rfl

/-- Complexity bound predicate: $\mathcal{X}$ is an adapted Malcev basis for $(G/\Gamma, F)$,
$2 \le Q$, $d \le Q$, and Lie bracket structure constants $[X_i, X_j] = \sum_r c_{i,j}^r X_r$
vanish for $r \le \max(i, j)$ and are rationals of height at most $Q$ for $r > \max(i, j)$. -/
def HasMalcevComplexityAtMost (s : ℕ) (F : ℕ → Subgroup G) (Γ : Subgroup G)
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) (Q : ℝ) : Prop :=
  IsAdaptedMalcevBasis s F Γ X ∧ 2 ≤ Q ∧ (d : ℝ) ≤ Q ∧
    ∀ i j r : Fin d, (r ≤ max i j → X.repr ⁅X i, X j⁆ r = 0) ∧
      (max i j < r → ∃ q : ℚ, X.repr ⁅X i, X j⁆ r = (q : ℝ) ∧
        |(q.num : ℝ)| ≤ Q ∧ (q.den : ℝ) ≤ Q)

@[simp, grind =] theorem hasMalcevComplexityAtMost_iff (s : ℕ) (F : ℕ → Subgroup G)
    (Γ : Subgroup G) (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (Q : ℝ) :
    HasMalcevComplexityAtMost s F Γ X Q ↔
      IsAdaptedMalcevBasis s F Γ X ∧ 2 ≤ Q ∧ (d : ℝ) ≤ Q ∧
        ∀ i j r : Fin d, (r ≤ max i j → X.repr ⁅X i, X j⁆ r = 0) ∧
          (max i j < r → ∃ q : ℚ, X.repr ⁅X i, X j⁆ r = (q : ℝ) ∧
            |(q.num : ℝ)| ≤ Q ∧ (q.den : ℝ) ≤ Q) := Iff.rfl

/-- Upward monotonicity of `HasMalcevComplexityAtMost` along $Q \le Q'$. -/
theorem HasMalcevComplexityAtMost.mono {s : ℕ} {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)} {Q Q' : ℝ}
    (hQ : HasMalcevComplexityAtMost s F Γ X Q) (hle : Q ≤ Q') :
    HasMalcevComplexityAtMost s F Γ X Q' :=
  ⟨hQ.1, hQ.2.1.trans hle, hQ.2.2.1.trans hle, fun i j r ↦ ⟨(hQ.2.2.2 i j r).1, fun hr ↦
    let ⟨q, hq, hn, hd⟩ := (hQ.2.2.2 i j r).2 hr; ⟨q, hq, hn.trans hle, hd.trans hle⟩⟩⟩

end AdaptedMalcevBasis
end QuotientGroup

/-! ### Section 2: Circle Phase Polynomials, Smoothness Norms, Horizontal Characters, and
Equidistribution -/

namespace AddCircle

private lemma mk_one_eq_mk_iff {a b : ℝ} :
    (QuotientAddGroup.mk a : AddCircle (1 : ℝ)) = QuotientAddGroup.mk b ↔
      ∃ m : ℤ, a - b = (m : ℝ) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]; simp [AddSubgroup.mem_zmultiples_iff, eq_comm]

private lemma norm_mk_one_le_abs (r : ℝ) :
    ‖(QuotientAddGroup.mk r : AddCircle (1 : ℝ))‖ ≤ |r| := by
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]; simpa using round_le r 0

private lemma exists_real_lift_lt_of_norm_lt {u : AddCircle (1 : ℝ)} {c : ℝ}
    (hu : ‖u‖ < c) : ∃ r : ℝ, QuotientAddGroup.mk r = u ∧ |r| < c := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one] at hu
  exact ⟨x - (round x : ℝ), mk_one_eq_mk_iff.mpr ⟨-round x, by push_cast; ring⟩, hu⟩

/-- Every $x \in \mathbb{R}$ differs from an integer $m$ by
$\pm \|x \bmod 1\|_{\mathbb{R}/\mathbb{Z}}$. -/
theorem exists_int_sign_mul_norm (x : ℝ) :
    ∃ (m : ℤ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      x - (m : ℝ) = ε * ‖(QuotientAddGroup.mk x : AddCircle (1 : ℝ))‖ := by
  have hnorm : ‖(QuotientAddGroup.mk x : AddCircle (1 : ℝ))‖ = |x - (round x : ℝ)| := by
    rw [AddCircle.norm_eq]; simp
  rcases le_or_gt 0 (x - (round x : ℝ)) with h | h
  · exact ⟨round x, 1, Or.inl rfl, by rw [one_mul, hnorm, abs_of_nonneg h]⟩
  · exact ⟨round x, -1, Or.inr rfl, by rw [neg_one_mul, hnorm, abs_of_neg h]; ring⟩

/-- Iterated unit forward difference $(\Delta_1^j P)(n)$ of $P : \mathbb{Z} \to
\mathbb{R}/\mathbb{Z}$. -/
def iterFwdDiff : ℕ → (ℤ → AddCircle (1 : ℝ)) → ℤ → AddCircle (1 : ℝ)
  | 0, P, n => P n
  | j + 1, P, n => iterFwdDiff j P (n + 1) - iterFwdDiff j P n

lemma iterFwdDiff_def (j : ℕ) (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff j P n = match j with
      | 0 => P n | k + 1 => iterFwdDiff k P (n + 1) - iterFwdDiff k P n := by cases j <;> rfl

@[simp, grind =] theorem iterFwdDiff_zero (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff 0 P n = P n := rfl

@[simp, grind =] theorem iterFwdDiff_succ (j : ℕ) (P : ℤ → AddCircle (1 : ℝ)) (n : ℤ) :
    iterFwdDiff (j + 1) P n = iterFwdDiff j P (n + 1) - iterFwdDiff j P n := rfl

/-- Binomial phase polynomial $P(n) = \sum_{j=0}^s \binom{n}{j}\alpha_j$ in
$\mathbb{R}/\mathbb{Z}$. -/
def binomPoly (s : ℕ) (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) : AddCircle (1 : ℝ) :=
  ∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j

lemma binomPoly_def (s : ℕ) (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) :
    binomPoly s α n = ∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j := rfl

@[simp, grind =] theorem binomPoly_zero_deg (α : ℕ → AddCircle (1 : ℝ)) (n : ℤ) :
    binomPoly 0 α n = α 0 := by simp [binomPoly_def]

@[simp, grind =] theorem binomPoly_eval_zero (s : ℕ) (α : ℕ → AddCircle (1 : ℝ)) :
    binomPoly s α 0 = α 0 := by
  rw [binomPoly_def, Finset.sum_range_succ']; simp [Ring.choose_zero_succ]

/-- The $k$-th forward difference of a degree-$s$ binomial phase polynomial shifts the binomial
indices by $k$ for all $k \le s$. -/
theorem iterFwdDiff_binomPoly {s : ℕ} (α : ℕ → AddCircle (1 : ℝ)) :
    ∀ k ≤ s, ∀ n : ℤ,
      iterFwdDiff k (binomPoly s α) n = ∑ j ∈ Finset.Icc k s, Ring.choose n (j - k) • α j
  | 0, _, n => by
    simp only [iterFwdDiff_zero, binomPoly_def, Nat.sub_zero]
    rw [show Finset.range (s + 1) = Finset.Icc 0 s by ext j; simp]
  | k + 1, hks, n => by
    rw [iterFwdDiff_succ, iterFwdDiff_binomPoly α k (Nat.le_of_succ_le hks) (n + 1),
      iterFwdDiff_binomPoly α k (Nat.le_of_succ_le hks) n, ← Finset.sum_sub_distrib,
      show Finset.Icc k s = insert k (Finset.Icc (k + 1) s) by ext j; simp; omega,
      Finset.sum_insert (by simp)]
    simp only [Nat.sub_self, Ring.choose_zero_right, sub_self, zero_add]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hkj := (Finset.mem_Icc.mp hj).1
    rw [show j - k = (j - (k + 1)) + 1 by omega, Ring.choose_succ_succ, add_smul,
      add_sub_cancel_right]

/-- Evaluating the $j$-th forward difference of `binomPoly s α` at $0$ recovers $\alpha_j$. -/
theorem iterFwdDiff_binomPoly_zero {s j : ℕ} (hj : j ≤ s) (α : ℕ → AddCircle (1 : ℝ)) :
    iterFwdDiff j (binomPoly s α) 0 = α j := by
  rw [iterFwdDiff_binomPoly α j hj 0,
    show Finset.Icc j s = insert j (Finset.Icc (j + 1) s) by ext m; simp; omega,
    Finset.sum_insert (by simp)]
  simp only [Nat.sub_self, Ring.choose_zero_right, one_smul]
  rw [Finset.sum_eq_zero fun m hm ↦ ?_, add_zero]
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
    (by have := (Finset.mem_Icc.mp hm).1; omega : m - j ≠ 0)
  rw [hr, Ring.choose_zero_succ, zero_smul]

/-- Smoothness norm $\|P\|_{C^\infty[N]} = \max_{1 \le j \le s} N^j
\|(\Delta_1^j P)(0)\|_{\mathbb{R}/\mathbb{Z}}$ of $P : \mathbb{Z} \to \mathbb{R}/\mathbb{Z}$. -/
noncomputable def smoothnessNorm (s N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) : ℝ :=
  (Finset.Icc 1 s).fold max 0 fun j ↦ (N : ℝ) ^ j * ‖iterFwdDiff j P 0‖

lemma smoothnessNorm_def (s N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N P =
      (Finset.Icc 1 s).fold max 0 fun j ↦ (N : ℝ) ^ j * ‖iterFwdDiff j P 0‖ := rfl

@[simp, grind =] theorem smoothnessNorm_zero_deg (N : ℕ) (P : ℤ → AddCircle (1 : ℝ)) :
    smoothnessNorm 0 N P = 0 := by simp [smoothnessNorm_def]

/-- Exact smoothness norm formula $\|P\|_{C^\infty[N]} = \max_{1 \le j \le s}
N^j \|\alpha_j\|_{\mathbb{R}/\mathbb{Z}}$ for a binomial phase polynomial. -/
theorem smoothnessNorm_binomPoly (s N : ℕ) (α : ℕ → AddCircle (1 : ℝ)) :
    smoothnessNorm s N (binomPoly s α) =
      (Finset.Icc 1 s).fold max 0 fun j ↦ (N : ℝ) ^ j * ‖α j‖ :=
  Finset.fold_congr fun _ hj ↦ by rw [iterFwdDiff_binomPoly_zero (Finset.mem_Icc.mp hj).2]

/-- An element $\beta \in \mathbb{R}/\mathbb{Z}$ is **irrational** if $q \cdot \beta \ne 0$ for
every nonzero integer $q \in \mathbb{Z}$. -/
def IsIrrational (β : AddCircle (1 : ℝ)) : Prop := ∀ q : ℤ, q ≠ 0 → q • β ≠ 0

@[simp, grind =] theorem isIrrational_iff (β : AddCircle (1 : ℝ)) :
    IsIrrational β ↔ ∀ q : ℤ, q ≠ 0 → q • β ≠ 0 := Iff.rfl

/-- `r : AddCircle (1 : ℝ)` is irrational in `AddCircle 1` iff $r \in \mathbb{R}$ is
irrational. -/
theorem isIrrational_mk_iff (r : ℝ) :
    IsIrrational (r : AddCircle (1 : ℝ)) ↔ Irrational r := by
  refine ⟨fun h ⟨x, hx⟩ ↦ h (x.den : ℤ) (Int.natCast_ne_zero.mpr x.pos.ne') ?_,
    fun hr q hq h0 ↦ ?_⟩
  · rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zero, mk_one_eq_mk_iff]
    exact ⟨x.num, by
      rw [sub_zero, zsmul_eq_mul, Int.cast_natCast, ← hx, Rat.cast_def]; field_simp [x.pos.ne']⟩
  · rw [← QuotientAddGroup.mk_zsmul, ← QuotientAddGroup.mk_zero, mk_one_eq_mk_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have hqr : (q : ℝ) * r = (m : ℝ) := by simpa [zsmul_eq_mul] using hm
    exact hr ⟨(m : ℚ) / (q : ℚ), by
      have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      push_cast; field_simp [hq']; linarith⟩

/-- **Dirichlet pigeonhole approximation on $\mathbb{R}/\mathbb{Z}$**: for every $\alpha \in
\mathbb{R}$ and $P \ge 1$, there exists $1 \le q \le P$ with $\|q\alpha\|_{\mathbb{R}/\mathbb{Z}}
\le 1/P$. -/
theorem dirichlet_approx (α : ℝ) {P : ℕ} (hP : 1 ≤ P) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ P ∧
      ‖(QuotientAddGroup.mk ((q : ℝ) * α) : AddCircle (1 : ℝ))‖ ≤ 1 / (P : ℝ) := by
  obtain ⟨q, hq0, hqP, hle⟩ := Real.exists_nat_abs_mul_sub_round_le α (by omega : 0 < P)
  refine ⟨q, hq0, hqP, ?_⟩
  rw [AddCircle.norm_eq, inv_one, one_mul, mul_one]
  exact hle.trans (one_div_le_one_div_of_le (by positivity) (by linarith))

end AddCircle

namespace QuotientGroup

section HorizontalCharacters
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A **horizontal character** on $(G, \Gamma)$ is a continuous homomorphism
$\eta : G \to \mathbb{R}/\mathbb{Z}$ vanishing on $\Gamma$ (and automatically on $[G, G]$). -/
def IsHorizontalCharacter (Γ : Subgroup G) (η : G → AddCircle (1 : ℝ)) : Prop :=
  Continuous η ∧ (∀ x y : G, η (x * y) = η x + η y) ∧ ∀ γ ∈ Γ, η γ = 0

lemma isHorizontalCharacter_def (Γ : Subgroup G) (η : G → AddCircle (1 : ℝ)) :
    IsHorizontalCharacter Γ η =
      (Continuous η ∧ (∀ x y : G, η (x * y) = η x + η y) ∧ ∀ γ ∈ Γ, η γ = 0) := rfl

@[simp, grind =] theorem isHorizontalCharacter_iff (Γ : Subgroup G)
    (η : G → AddCircle (1 : ℝ)) :
    IsHorizontalCharacter Γ η ↔
      Continuous η ∧ (∀ x y : G, η (x * y) = η x + η y) ∧ ∀ γ ∈ Γ, η γ = 0 := Iff.rfl

/-- Every horizontal character maps $1_G$ to $0 \in \mathbb{R}/\mathbb{Z}$. -/
theorem IsHorizontalCharacter.map_one {Γ : Subgroup G} {η : G → AddCircle (1 : ℝ)}
    (hη : IsHorizontalCharacter Γ η) : η 1 = 0 := hη.2.2 1 Γ.one_mem

/-- Every horizontal character sends inverses to negatives. -/
theorem IsHorizontalCharacter.map_inv {Γ : Subgroup G} {η : G → AddCircle (1 : ℝ)}
    (hη : IsHorizontalCharacter Γ η) (x : G) : η x⁻¹ = -η x :=
  eq_neg_of_add_eq_zero_right (by rw [← hη.2.1, mul_inv_cancel, hη.map_one])

/-- Every horizontal character vanishes identically on the commutator subgroup $[G, G]$. -/
theorem IsHorizontalCharacter.map_commutator_eq_zero {Γ : Subgroup G}
    {η : G → AddCircle (1 : ℝ)} (hη : IsHorizontalCharacter Γ η)
    {c : G} (hc : c ∈ ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆) : η c = 0 := by
  let φ : G →* Multiplicative (AddCircle (1 : ℝ)) :=
    ⟨⟨fun g ↦ Multiplicative.ofAdd (η g), by simp [hη.map_one]⟩,
      fun _ _ ↦ by simp [hη.2.1]⟩
  have hle : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ ≤ φ.ker :=
    Subgroup.commutator_le.mpr fun _ _ _ _ ↦ by
      simp [MonoidHom.mem_ker, φ, commutatorElement_def, hη.2.1, hη.map_inv]
  simpa [MonoidHom.mem_ker, φ] using hle hc

end HorizontalCharacters

section MalcevCharFreq
variable {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G] [T2Space G]

/-- Representation of $\eta \circ \psi_{\mathcal{X}}^{-1}$ in Malcev coordinates by an integer
frequency vector $k \in \mathbb{Z}^d$. -/
def IsMalcevCharFreq (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (η : G → AddCircle (1 : ℝ)) (k : Fin d → ℤ) : Prop :=
  ∀ t : Fin d → ℝ, η (malcevCoordInv X t) = (∑ r : Fin d, (k r : ℝ) * t r : ℝ)

@[simp, grind =] theorem isMalcevCharFreq_iff
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (η : G → AddCircle (1 : ℝ)) (k : Fin d → ℤ) :
    IsMalcevCharFreq X η k ↔
      ∀ t : Fin d → ℝ, η (malcevCoordInv X t) = (∑ r : Fin d, (k r : ℝ) * t r : ℝ) :=
  Iff.rfl

/-- Uniqueness of the integer Malcev frequency vector $k \in \mathbb{Z}^d$. -/
theorem eq_of_isMalcevCharFreq
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    {η : G → AddCircle (1 : ℝ)} {k₁ k₂ : Fin d → ℤ}
    (hk₁ : IsMalcevCharFreq X η k₁) (hk₂ : IsMalcevCharFreq X η k₂) : k₁ = k₂ := by
  classical
  ext r; by_contra hne
  have hn : (k₁ r : ℝ) - (k₂ r : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  let t : Fin d → ℝ := Pi.single r (2 * ((k₁ r : ℝ) - (k₂ r : ℝ)))⁻¹
  obtain ⟨m, hm⟩ := AddCircle.mk_one_eq_mk_iff.mp ((hk₁ t).symm.trans (hk₂ t))
  simp only [t, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, ← sub_mul] at hm
  have : 2 * m = 1 := Int.cast_injective
    (show ((2 * m : ℤ) : ℝ) = (1 : ℤ) by push_cast; rw [← hm]; field_simp [hn])
  omega

/-- Malcev modulus $\|\eta\|_{\mathcal{X}} = \max_r |k_r| \in \mathbb{N}$ of a horizontal character
with frequency $k \in \mathbb{Z}^d$ (and $0$ if none exists). -/
noncomputable def malcevCharModulus
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G))
    (η : G → AddCircle (1 : ℝ)) : ℕ := by
  classical
  exact if h : ∃ k : Fin d → ℤ, IsMalcevCharFreq X η k then
    Finset.univ.sup fun r : Fin d ↦ (Classical.choose h r).natAbs
  else 0

/-- Exact evaluation of `malcevCharModulus X η` from a witnessing frequency vector $k$. -/
theorem malcevCharModulus_of_isMalcevCharFreq
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    {η : G → AddCircle (1 : ℝ)} {k : Fin d → ℤ} (hk : IsMalcevCharFreq X η k) :
    malcevCharModulus X η = Finset.univ.sup fun r : Fin d ↦ (k r).natAbs := by
  classical
  have hex : ∃ k' : Fin d → ℤ, IsMalcevCharFreq X η k' := ⟨k, hk⟩
  simp only [malcevCharModulus, hex, ↓reduceDIte]
  rw [eq_of_isMalcevCharFreq (Classical.choose_spec hex) hk]

@[simp] theorem malcevCharModulus_zero
    (X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)) :
    malcevCharModulus X 0 = 0 := by
  have hk0 : IsMalcevCharFreq X 0 0 := fun _ ↦ by simp
  simp [malcevCharModulus_of_isMalcevCharFreq hk0]

end MalcevCharFreq

private lemma addCircle_hom_eq_zero_of_small {ψ : ℝ →+ AddCircle (1 : ℝ)} {B : ℝ}
    (hcont : Continuous ψ) (hB : 0 < B) (hB0 : ψ (1 / B) = 0)
    (hsmall : ∀ s : ℝ, |s| ≤ 1 / B → ‖ψ s‖ < 1 / 3) (t : ℝ) : ψ t = 0 := by
  have hdyadic (n : ℕ) : ψ (1 / (B * (2 : ℝ) ^ n)) = 0 := by
    induction n with
    | zero => rw [pow_zero, mul_one]; exact hB0
    | succ n ih =>
      have h2 : (2 : ℕ) • ψ (1 / (B * (2 : ℝ) ^ (n + 1))) = 0 := by
        rw [← map_nsmul, two_nsmul,
          show 1 / (B * (2 : ℝ) ^ (n + 1)) + 1 / (B * (2 : ℝ) ^ (n + 1)) =
            1 / (B * (2 : ℝ) ^ n) by ring, ih]
      obtain ⟨r, hr_mk, hr⟩ := AddCircle.exists_real_lift_lt_of_norm_lt <|
        hsmall (1 / (B * (2 : ℝ) ^ (n + 1))) <| by
          rw [abs_of_pos (by positivity)]
          exact one_div_le_one_div_of_le hB
            (le_mul_of_one_le_right hB.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
      obtain ⟨m, hm⟩ := AddCircle.mk_one_eq_mk_iff.mp
        (show (QuotientAddGroup.mk ((2 : ℝ) * r) : AddCircle (1 : ℝ)) =
            QuotientAddGroup.mk 0 by
          rw [two_mul, QuotientAddGroup.mk_add, ← two_nsmul, hr_mk, h2,
            QuotientAddGroup.mk_zero])
      have hm0 : m = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        rw [← hm, sub_zero, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)] at h1; linarith
      rw [← hr_mk, show r = 0 by rw [hm0, Int.cast_zero, sub_zero] at hm; linarith,
        QuotientAddGroup.mk_zero]
  by_contra hne
  obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ)))
    ‖ψ t‖ (norm_pos_iff.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (B * ε))
  let δn : ℝ := 1 / (B * (2 : ℝ) ^ n); have hδn_pos : 0 < δn := by positivity
  have hstep_lt : δn < ε := by
    have hgt : 1 / (B * ε) < (2 : ℝ) ^ n := lt_trans hn (by exact_mod_cast Nat.lt_two_pow_self)
    have hlt' := (one_div_lt (by positivity) (mul_pos hB hε_pos)).mpr hgt
    rw [div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).mp hlt']
  let s : ℝ := t - (⌊t / δn⌋ : ℝ) * δn
  have hs0 : 0 ≤ s := sub_nonneg.mpr ((le_div_iff₀ hδn_pos).mp (Int.floor_le _))
  have hs_lt : s < δn := by linarith [(div_lt_iff₀ hδn_pos).mp (Int.lt_floor_add_one (t / δn))]
  have hlt_norm : ‖ψ s‖ < ‖ψ t‖ := by
    have h1 := hε (show dist s 0 < ε by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs_lt.trans hstep_lt)
    rwa [ψ.map_zero, dist_zero_right] at h1
  have hψs : ψ s = ψ t := by
    rw [map_sub, ← zsmul_eq_mul, map_zsmul, hdyadic n, zsmul_zero, sub_zero]
  exact lt_irrefl _ (hψs ▸ hlt_norm)

/-- Every continuous additive homomorphism $\phi : \mathbb{R} \to \mathbb{R}/\mathbb{Z}$ vanishing
at $1$ has the form $\phi(t) = k t \bmod 1$ for some integer $k \in \mathbb{Z}$. -/
theorem exists_int_eq_mk_of_continuous_addCircle {ϕ : ℝ → AddCircle (1 : ℝ)}
    (hcont : Continuous ϕ) (hadd : ∀ x y : ℝ, ϕ (x + y) = ϕ x + ϕ y) (h1 : ϕ 1 = 0) :
    ∃ k : ℤ, ∀ t : ℝ, ϕ t = QuotientAddGroup.mk ((k : ℝ) * t) := by
  let f : ℝ →+ AddCircle (1 : ℝ) := AddMonoidHom.mk' ϕ hadd
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := (0 : ℝ))) (1 / 6) (by positivity)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / δ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := (one_div_pos.mpr hδ_pos).trans hM_gt
  have hinv_lt (s : ℝ) (hs : |s| ≤ 1 / (M : ℝ)) : ‖ϕ s‖ < 1 / 6 := by
    have h := hδ (show dist s 0 < δ by
      rw [Real.dist_eq, sub_zero]; exact hs.trans_lt ((one_div_lt hM_pos hδ_pos).mpr hM_gt))
    have h0 : ϕ 0 = 0 := f.map_zero; rwa [h0, dist_zero_right] at h
  obtain ⟨c₀, hc₀_mk, hc₀_lt⟩ := AddCircle.exists_real_lift_lt_of_norm_lt
    (hinv_lt (1 / (M : ℝ)) (by rw [abs_of_pos (one_div_pos.mpr hM_pos)]))
  have hfM : M • ϕ (1 / (M : ℝ)) = 0 := by
    have hmap := map_nsmul f M (1 / (M : ℝ))
    simp only [f, AddMonoidHom.mk'_apply, nsmul_eq_mul, mul_one_div_cancel hM_pos.ne', h1] at hmap
    exact hmap.symm
  obtain ⟨k, hk_eq⟩ := AddCircle.mk_one_eq_mk_iff.mp
    (show (QuotientAddGroup.mk ((M : ℝ) * c₀) : AddCircle (1 : ℝ)) = QuotientAddGroup.mk 0 by
      rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul, hc₀_mk, hfM, QuotientAddGroup.mk_zero])
  have hk : (k : ℝ) = (M : ℝ) * c₀ := by linarith
  let ψ : ℝ →+ AddCircle (1 : ℝ) :=
    AddMonoidHom.mk' (fun t ↦ ϕ t - QuotientAddGroup.mk ((k : ℝ) * t)) fun _ _ ↦ by
      rw [hadd, mul_add, QuotientAddGroup.mk_add]; abel
  refine ⟨k, fun t ↦ sub_eq_zero.mp (addCircle_hom_eq_zero_of_small (ψ := ψ)
    (hcont.sub (continuous_quotient_mk'.comp (continuous_const.mul continuous_id))) hM_pos ?_
    (fun s hs ↦ ?_) t)⟩
  · simp only [ψ, AddMonoidHom.mk'_apply, hk]
    rw [show (M : ℝ) * c₀ * (1 / (M : ℝ)) = c₀ by field_simp [hM_pos.ne'], hc₀_mk, sub_self]
  · have hks : |(k : ℝ) * s| < 1 / 6 := by
      rw [hk, abs_mul, abs_mul, abs_of_pos hM_pos]
      exact ((mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq
        (by field_simp [hM_pos.ne'])).trans_lt hc₀_lt
    exact (norm_sub_le _ _).trans_lt ((add_lt_add (hinv_lt s hs)
      ((AddCircle.norm_mk_one_le_abs _).trans_lt hks)).trans_eq (by norm_num))

section CharFreqExistence
variable {d : ℕ} {G : Type*} [Group G] [MetricSpace G]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [LieGroup (𝓡 d) ∞ G]

/-- Every horizontal character $\eta : G \to \mathbb{R}/\mathbb{Z}$ on a nilmanifold with an
adapted Malcev basis $\mathcal{X}$ admits an integer Malcev frequency vector
$k \in \mathbb{Z}^d$. -/
theorem exists_isMalcevCharFreq_of_isHorizontalCharacter {s : ℕ} {F : ℕ → Subgroup G}
    {Γ : Subgroup G} {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) {η : G → AddCircle (1 : ℝ)}
    (hη : IsHorizontalCharacter Γ η) : ∃ k : Fin d → ℤ, IsMalcevCharFreq X η k := by
  classical
  have hex (r : Fin d) : ∃ kr : ℤ, ∀ t : ℝ,
      η (lieExp (I := 𝓡 d) (t • X r)) = QuotientAddGroup.mk ((kr : ℝ) * t) := by
    refine exists_int_eq_mk_of_continuous_addCircle
      ((hη.1.comp (contMDiff_oneParameterSubgroup (I := 𝓡 d) (X r)).continuous).congr
        fun _ ↦ by simp) (fun _ _ ↦ by rw [lieExp_add_smul, hη.2.1]) ?_
    rw [← malcevCoordInv_single X r 1]; refine hη.2.2 _ ?_
    rw [← SetLike.mem_coe, hX.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact ⟨_, ⟨Pi.single r (1 : ℤ), by ext j; by_cases hj : j = r <;> simp [hj]⟩, rfl⟩
  choose k hk using hex; refine ⟨k, fun t ↦ ?_⟩
  have hprod : ∀ l : List G, η l.prod = (l.map η).sum := fun l ↦ by
    induction l with
    | nil => exact hη.map_one
    | cons _ _ ih => rw [List.prod_cons, hη.2.1, List.map_cons, List.sum_cons, ih]
  rw [malcevCoordInv_def, hprod, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_def, hk]; rw [← QuotientAddGroup.mk_sum]

/-- A horizontal character $\eta$ has positive Malcev modulus $\|\eta\|_{\mathcal{X}} > 0$ iff
$\eta \ne 0$. -/
theorem malcevCharModulus_pos_iff {s : ℕ} {F : ℕ → Subgroup G} {Γ : Subgroup G}
    {X : Module.Basis (Fin d) ℝ (LeftInvariantDerivation (𝓡 d) G)}
    (hX : IsAdaptedMalcevBasis s F Γ X) {η : G → AddCircle (1 : ℝ)}
    (hη : IsHorizontalCharacter Γ η) : 0 < malcevCharModulus X η ↔ η ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_isMalcevCharFreq_of_isHorizontalCharacter hX hη
  rw [malcevCharModulus_of_isMalcevCharFreq hk]
  refine ⟨fun hpos h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hk0 : IsMalcevCharFreq X η 0 := fun _ ↦ by simp [h0]
    simp [eq_of_isMalcevCharFreq hk hk0] at hpos
  · by_contra hle
    have hsup0 : (Finset.univ.sup fun r : Fin d ↦ (k r).natAbs) = 0 :=
      Nat.eq_zero_of_le_zero (not_lt.mp hle)
    have hk0 (r : Fin d) : k r = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero
      (hsup0 ▸ Finset.le_sup (f := fun j : Fin d ↦ (k j).natAbs) (Finset.mem_univ r)))
    apply hne; ext g; obtain ⟨t, rfl⟩ := hX.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2 g
    rw [hk t]; simp [hk0]

end CharFreqExistence

section Equidistribution

/-- Quantitative $\delta$-equidistribution of $(g(n)\Gamma)_{n=1}^N$ in $(G/\Gamma, \mu)$ against
all bounded coset-Lipschitz observables. -/
def IsQuantitativelyEquidistributed {G : Type*} [Group G] [PseudoMetricSpace G]
    (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
    (δ : ℝ) (N : ℕ) (g : ℤ → G) : Prop :=
  ∀ F : G ⧸ Γ → ℂ, IsCosetLipschitz Γ F →
    ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, F (QuotientGroup.mk (g (n : ℤ))) -
      ∫ x, F x ∂μ‖ ≤ δ * cosetLipNorm Γ F

@[simp, grind =] theorem isQuantitativelyEquidistributed_iff {G : Type*} [Group G]
    [PseudoMetricSpace G] (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
    (δ : ℝ) (N : ℕ) (g : ℤ → G) :
    IsQuantitativelyEquidistributed Γ μ δ N g ↔
      ∀ F : G ⧸ Γ → ℂ, IsCosetLipschitz Γ F →
        ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, F (QuotientGroup.mk (g (n : ℤ))) -
          ∫ x, F x ∂μ‖ ≤ δ * cosetLipNorm Γ F := Iff.rfl

/-- Qualitative equidistribution of $(g(n)\Gamma)_{n \ge 1}$ in $(G/\Gamma, \mu)$ against all
continuous observables $F \in C(G/\Gamma, \mathbb{C})$. -/
def IsQualitativelyEquidistributed {G : Type*} [Group G] [TopologicalSpace G]
    (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
    (g : ℤ → G) : Prop :=
  ∀ F : G ⧸ Γ → ℂ, Continuous F →
    Filter.Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) *
        ∑ n ∈ Finset.Icc 1 N, F (QuotientGroup.mk (g (n : ℤ))))
      Filter.atTop (nhds (∫ x, F x ∂μ))

@[simp, grind =] theorem isQualitativelyEquidistributed_iff {G : Type*} [Group G]
    [TopologicalSpace G] (Γ : Subgroup G) [MeasurableSpace (G ⧸ Γ)] (μ : Measure (G ⧸ Γ))
    (g : ℤ → G) :
    IsQualitativelyEquidistributed Γ μ g ↔
      ∀ F : G ⧸ Γ → ℂ, Continuous F →
        Filter.Tendsto (fun N : ℕ ↦ ((N : ℂ)⁻¹) *
            ∑ n ∈ Finset.Icc 1 N, F (QuotientGroup.mk (g (n : ℤ))))
          Filter.atTop (nhds (∫ x, F x ∂μ)) := Iff.rfl

end Equidistribution
end QuotientGroup

namespace Group

/-- $(K, N)$-smoothness of a polynomial sequence $\varepsilon \in \mathrm{poly}(\mathbb{Z}, F)$. -/
def IsSmoothPolySeq {G : Type*} [Group G] [PseudoMetricSpace G]
    (F : ℕ → Subgroup G) (K : ℝ) (N : ℕ) (ε : ℤ → G) : Prop :=
  IsPolySeq F ε ∧ 0 ≤ K ∧ 1 ≤ N ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ N → dist (ε (n : ℤ)) 1 ≤ K) ∧
    ∀ n : ℕ, 1 ≤ n → n ≤ N → dist (ε (n : ℤ)) (ε ((n : ℤ) - 1)) ≤ K / (N : ℝ)

lemma isSmoothPolySeq_def {G : Type*} [Group G] [PseudoMetricSpace G]
    (F : ℕ → Subgroup G) (K : ℝ) (N : ℕ) (ε : ℤ → G) :
    IsSmoothPolySeq F K N ε =
      (IsPolySeq F ε ∧ 0 ≤ K ∧ 1 ≤ N ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N → dist (ε (n : ℤ)) 1 ≤ K) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          dist (ε (n : ℤ)) (ε ((n : ℤ) - 1)) ≤ K / (N : ℝ)) := rfl

@[simp, grind =] theorem isSmoothPolySeq_iff {G : Type*} [Group G] [PseudoMetricSpace G]
    (F : ℕ → Subgroup G) (K : ℝ) (N : ℕ) (ε : ℤ → G) :
    IsSmoothPolySeq F K N ε ↔
      IsPolySeq F ε ∧ 0 ≤ K ∧ 1 ≤ N ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N → dist (ε (n : ℤ)) 1 ≤ K) ∧
        ∀ n : ℕ, 1 ≤ n → n ≤ N →
          dist (ε (n : ℤ)) (ε ((n : ℤ) - 1)) ≤ K / (N : ℝ) := Iff.rfl

/-- $Q$-rational periodicity of a polynomial sequence $\gamma \in \mathrm{poly}(\mathbb{Z}, F)$
relative to $\Gamma \le G$. -/
def IsPeriodicPolySeq {G : Type*} [Group G] (F : ℕ → Subgroup G) (Γ : Subgroup G)
    (Q : ℝ) (γ : ℤ → G) : Prop :=
  IsPolySeq F γ ∧
    (∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ ∀ n : ℤ, (γ n)⁻¹ * γ (n + (q : ℤ)) ∈ Γ) ∧
    ∀ n : ℤ, ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Q ∧ γ n ^ m ∈ Γ

lemma isPeriodicPolySeq_def {G : Type*} [Group G] (F : ℕ → Subgroup G) (Γ : Subgroup G)
    (Q : ℝ) (γ : ℤ → G) :
    IsPeriodicPolySeq F Γ Q γ =
      (IsPolySeq F γ ∧
        (∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
          ∀ n : ℤ, (γ n)⁻¹ * γ (n + (q : ℤ)) ∈ Γ) ∧
        ∀ n : ℤ, ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Q ∧ γ n ^ m ∈ Γ) := rfl

@[simp, grind =] theorem isPeriodicPolySeq_iff {G : Type*} [Group G] (F : ℕ → Subgroup G)
    (Γ : Subgroup G) (Q : ℝ) (γ : ℤ → G) :
    IsPeriodicPolySeq F Γ Q γ ↔
      IsPolySeq F γ ∧
        (∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ Q ∧
          ∀ n : ℤ, (γ n)⁻¹ * γ (n + (q : ℤ)) ∈ Γ) ∧
        ∀ n : ℤ, ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Q ∧ γ n ^ m ∈ Γ := Iff.rfl

end Group

/-! ### Section 3: Canonical Euclidean Torus Malcev Model -/

namespace QuotientGroup
section EuclideanTorusModel

/-- Standard integer lattice $\mathbb{Z}^d$ inside `Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
def euclideanIntLattice (d : ℕ) : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin d))) where
  carrier := {g | ∀ i : Fin d, ∃ k : ℤ, (Multiplicative.toAdd g).ofLp i = (k : ℝ)}
  mul_mem' ha hb i := let ⟨ka, hka⟩ := ha i; let ⟨kb, hkb⟩ := hb i
    ⟨ka + kb, by simp [toAdd_mul, hka, hkb]⟩
  one_mem' _ := ⟨0, by simp⟩
  inv_mem' ha i := let ⟨k, hk⟩ := ha i; ⟨-k, by simp [toAdd_inv, hk]⟩

@[simp, grind =] theorem mem_euclideanIntLattice_iff {d : ℕ}
    {g : Multiplicative (EuclideanSpace ℝ (Fin d))} :
    g ∈ euclideanIntLattice d ↔
      ∀ i : Fin d, ∃ k : ℤ, (Multiplicative.toAdd g).ofLp i = (k : ℝ) := Iff.rfl

/-- `euclideanIntLattice d` is a uniform lattice in `Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
instance instIsUniformLatticeEuclideanIntLattice (d : ℕ) :
    PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice (euclideanIntLattice d) := by
  have _ : (euclideanIntLattice d).IsCocompact := ⟨⟨by
    let q : (Fin d → ℝ) → Multiplicative (EuclideanSpace ℝ (Fin d)) ⧸ euclideanIntLattice d :=
      fun t ↦ QuotientGroup.mk (Multiplicative.ofAdd (WithLp.toLp 2 t))
    rw [show (Set.univ : Set (_ ⧸ euclideanIntLattice d)) =
        q '' Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 from by
      ext u; simp only [Set.mem_univ, Set.mem_image, Set.mem_pi, true_iff, forall_true_left]
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
      refine ⟨fun i ↦ Int.fract ((Multiplicative.toAdd g).ofLp i),
        fun _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      rw [QuotientGroup.eq, mem_euclideanIntLattice_iff]; intro i
      refine ⟨⌊(Multiplicative.toAdd g).ofLp i⌋, ?_⟩
      simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, WithLp.ofLp_add, WithLp.ofLp_neg,
        Pi.add_apply, Pi.neg_apply, Int.fract]; ring]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (continuous_quotient_mk'.comp (continuous_ofAdd.comp (PiLp.continuous_toLp 2 _)))⟩⟩
  refine ⟨discreteTopology_iff_isOpen_singleton_one.mpr <| Metric.isOpen_iff.mpr ?_⟩
  rintro _ (rfl : _ = (1 : euclideanIntLattice d))
  refine ⟨1 / 2, by positivity, fun y hy ↦ Set.mem_singleton_iff.mpr (Subtype.ext ?_)⟩
  ext i; obtain ⟨k, hk⟩ := y.property i
  have hnorm : |(k : ℝ)| < 1 / 2 := by
    simpa [hk, Real.norm_eq_abs] using (PiLp.norm_apply_le (Multiplicative.toAdd y.val) i).trans_lt
      (by simpa [Subtype.dist_eq, dist_eq_norm] using Metric.mem_ball.mp hy)
  have hk0 : k = 0 := by
    by_contra hne; linarith [show (1 : ℝ) ≤ |(k : ℝ)| by exact_mod_cast Int.one_le_abs hne]
  simp [hk, hk0]

section Haar
variable (d : ℕ)
  [MeasurableSpace (Multiplicative (EuclideanSpace ℝ (Fin d)) ⧸ euclideanIntLattice d)]
  [BorelSpace (Multiplicative (EuclideanSpace ℝ (Fin d)) ⧸ euclideanIntLattice d)]

/-- Normalized Haar probability measure on $\mathbb{R}^d / \mathbb{Z}^d$. -/
noncomputable def euclideanTorusHaar :
    Measure (Multiplicative (EuclideanSpace ℝ (Fin d)) ⧸ euclideanIntLattice d) :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _)

lemma euclideanTorusHaar_def :
    euclideanTorusHaar d = Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts _) := rfl

instance instIsProbabilityMeasureEuclideanTorusHaar :
    IsProbabilityMeasure (euclideanTorusHaar d) where
  measure_univ := by
    rw [euclideanTorusHaar_def, ← TopologicalSpace.PositiveCompacts.coe_top]
    exact Measure.haarMeasure_self

instance instSMulInvariantMeasureEuclideanTorusHaar :
    SMulInvariantMeasure (Multiplicative (EuclideanSpace ℝ (Fin d)))
      (Multiplicative (EuclideanSpace ℝ (Fin d)) ⧸ euclideanIntLattice d)
      (euclideanTorusHaar d) :=
  ⟨fun c _ _ ↦ by
    rw [show (fun x : _ ⧸ euclideanIntLattice d ↦ c • x) = (QuotientGroup.mk c * ·) from
      funext fun x ↦ Quotient.inductionOn x fun _ ↦ rfl, euclideanTorusHaar_def]
    exact MeasureTheory.measure_preimage_mul _ _ _⟩

end Haar

/-- Canonical orthonormal Malcev basis of `LeftInvariantDerivation (𝓡 d)
(Multiplicative (EuclideanSpace ℝ (Fin d)))`. -/
noncomputable def euclideanMalcevBasis (d : ℕ) :
    Module.Basis (Fin d) ℝ
      (LeftInvariantDerivation (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d)))) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.map
    (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))).toLinearEquiv.symm

lemma euclideanMalcevBasis_apply (d : ℕ) (r : Fin d) :
    euclideanMalcevBasis d r =
      (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))).symm
        (EuclideanSpace.single r 1) := by simp [euclideanMalcevBasis]

/-- On `Multiplicative (EuclideanSpace ℝ (Fin d))`, `lieExp` agrees with `Multiplicative.ofAdd`
under the canonical derivation–model identification. -/
theorem lieExp_euclidean_eq {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    lieExp (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
      ((leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))).symm v) =
      Multiplicative.ofAdd v := by
  let _ : LieGroup (𝓡 d) (minSmoothness ℝ 3) (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
    LieGroup.minSmoothness_of_isRCLikeNormedField
  let vg : GroupLieAlgebra (𝓡 d) (Multiplicative (EuclideanSpace ℝ (Fin d))) := v
  rw [lieExp_eq_mulInvariantExp, mulInvariantExp_eq_mulInvariantIntegralCurve,
    show leftInvariantDerivationEquivGroupLieAlgebra (I := 𝓡 d)
        (G := Multiplicative (EuclideanSpace ℝ (Fin d))) BoundarylessManifold.isInteriorPoint
        ((leftInvariantDerivationLinearIsometryEquivModelVectorSpace
          (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))).symm v) = vg by
      rw [← leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply]
      exact (leftInvariantDerivationLinearIsometryEquivModelVectorSpace (I := 𝓡 d)
        (G := Multiplicative (EuclideanSpace ℝ (Fin d)))).apply_symm_apply v]
  let γ : ℝ → Multiplicative (EuclideanSpace ℝ (Fin d)) := fun t ↦ Multiplicative.ofAdd (t • v)
  have hcurve : γ = mulInvariantIntegralCurve (I := 𝓡 d)
      (G := Multiplicative (EuclideanSpace ℝ (Fin d))) vg 1 := by
    refine eq_mulInvariantIntegralCurve _ 1 (by simp only [γ, zero_smul, ofAdd_zero]) fun t ↦ ?_
    have hderiv : HasMFDerivAt (𝓡 d) (𝓡 d)
        (fun x : Multiplicative (EuclideanSpace ℝ (Fin d)) ↦ γ t * x) 1
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) :=
      (hasMFDerivAt_iff_hasFDerivAt (f := fun x : EuclideanSpace ℝ (Fin d) ↦ t • v + x)).mpr
        ((hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin d))).const_add (t • v))
    rw [show mulInvariantVectorField (I := 𝓡 d)
        (G := Multiplicative (EuclideanSpace ℝ (Fin d))) vg (γ t) =
        (v : TangentSpace (𝓡 d) (γ t)) by
      rw [GroupLieAlgebra.mulInvariantVectorField_apply]
      change mfderiv (𝓡 d) (𝓡 d) (γ t * ·) 1 v = v; exact congrArg (fun L ↦ L v) hderiv.mfderiv]
    exact (hasMFDerivAt_iff_hasFDerivAt (f := fun s : ℝ ↦ s • v)).mpr
      ((hasFDerivAt_id t).smul_const v)
  simpa [γ] using (congrFun hcurve 1).symm

@[simp, grind =] theorem malcevCoordInv_euclideanMalcevBasis {d : ℕ} (t : Fin d → ℝ) :
    malcevCoordInv (euclideanMalcevBasis d) t = Multiplicative.ofAdd (WithLp.toLp 2 t) := by
  have hprod : ∀ l : List (EuclideanSpace ℝ (Fin d)),
      (l.map Multiplicative.ofAdd).prod = Multiplicative.ofAdd l.sum := fun l ↦ by
    induction l with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, ofAdd_add]
  have hterm (r : Fin d) : lieExp (I := 𝓡 d) (t r • euclideanMalcevBasis d r) =
      Multiplicative.ofAdd (t r • EuclideanSpace.single r (1 : ℝ)) := by
    rw [euclideanMalcevBasis_apply, ← map_smul, lieExp_euclidean_eq]
  rw [malcevCoordInv_def]; simp_rw [hterm]
  rw [show (List.ofFn fun r : Fin d ↦
        Multiplicative.ofAdd (t r • EuclideanSpace.single r (1 : ℝ))) =
      (List.ofFn fun r : Fin d ↦ t r • EuclideanSpace.single r (1 : ℝ)).map
        Multiplicative.ofAdd by rw [List.map_ofFn]; rfl, hprod, List.sum_ofFn]
  congr 1; ext i; simp [Pi.single_apply]

/-- `euclideanMalcevBasis d` is an adapted Malcev basis for $\mathbb{R}^d / \mathbb{Z}^d$ with the
constant degree-$s$ abelian filtration whenever $1 \le s$ and $1 \le d$. -/
theorem isAdaptedMalcevBasis_euclideanTorus {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    IsAdaptedMalcevBasis s
      (fun n : ℕ ↦
        if n ≤ s then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin d)))) else ⊥)
      (euclideanIntLattice d) (euclideanMalcevBasis d) := by
  let F : ℕ → Subgroup (Multiplicative (EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ if n ≤ s then ⊤ else ⊥
  have hsc : SimplyConnectedSpace (Multiplicative (EuclideanSpace ℝ (Fin d))) := by
    have : ContractibleSpace (EuclideanSpace ℝ (Fin d)) :=
      (contractible_iff_id_nullhomotopic _).mpr ⟨0, ⟨{
        toFun := fun p ↦ (1 - (p.1 : ℝ)) • p.2, continuous_toFun := by fun_prop
        map_zero_left := fun _ ↦ by simp, map_one_left := fun _ ↦ by simp }⟩⟩
    exact (⟨Multiplicative.toAdd, continuous_id, continuous_id⟩ :
      Multiplicative (EuclideanSpace ℝ (Fin d)) ≃ₜ
        EuclideanSpace ℝ (Fin d)).toHomotopyEquiv.simplyConnectedSpace
  have hfil : Group.IsFiltration F := (Group.isFiltration_iff F).mpr
    ⟨by simp [F], by simp [F, hs], fun i j hij ↦ by
      dsimp only [F]; split_ifs with h1 h2
      exacts [le_rfl, absurd (hij.trans h1) h2, bot_le, le_rfl],
    fun _ _ ↦ (Subgroup.commutator_le.mpr fun _ _ _ _ ↦ by
      simp [commutatorElement_def]).trans bot_le⟩
  have hnilLat : (euclideanIntLattice d).IsNilmanifoldLattice s :=
    (Subgroup.isNilmanifoldLattice_iff s _).mpr ⟨by
      rw [Group.hasFiltrationDegree_lowerCentralFiltration_iff]
      exact le_bot_iff.mp <| ((⊤ : Subgroup _).lowerCentralSeries_antitone hs).trans <| by
        rw [Subgroup.top_lowerCentralSeries_one]
        exact Subgroup.commutator_le.mpr fun _ _ _ _ ↦ by simp [commutatorElement_def],
      inferInstance⟩
  have hsubLat (i : ℕ) (hi : i ≤ s) :
      PaperLib.GroupTheory.ArithmeticLattice.IsUniformLattice
        ((euclideanIntLattice d).subgroupOf (F i)) := by
    rw [show F i = ⊤ by simp [F, hi]]
    let liftQ : Multiplicative (EuclideanSpace ℝ (Fin d)) ⧸ euclideanIntLattice d →
        (⊤ : Subgroup _) ⧸ (euclideanIntLattice d).subgroupOf ⊤ :=
      Quotient.lift (fun g ↦ QuotientGroup.mk (s := (euclideanIntLattice d).subgroupOf ⊤)
        ⟨g, trivial⟩) (fun _ _ h ↦ QuotientGroup.eq.mpr
          ((QuotientGroup.leftRel_apply (s := euclideanIntLattice d)).mp h))
    have hsurj : Function.Surjective liftQ := fun u ↦
      let ⟨⟨g, _⟩, hg⟩ := QuotientGroup.mk_surjective u; ⟨QuotientGroup.mk g, hg⟩
    have _ : CompactSpace (Multiplicative (EuclideanSpace ℝ (Fin d)) ⧸ euclideanIntLattice d) :=
      (Subgroup.IsUniformLattice.t2Space_and_compactSpace_quotient
        _).2
    have hcomp : IsCompact (Set.univ : Set ((⊤ : Subgroup _) ⧸
        (euclideanIntLattice d).subgroupOf ⊤)) := by
      rw [← Set.range_eq_univ.mpr hsurj, ← Set.image_univ]
      exact isCompact_univ.image
        ((continuous_quotient_mk'.comp (continuous_id.subtype_mk _)).quotient_lift _)
    have _ : ((euclideanIntLattice d).subgroupOf (⊤ : Subgroup _)).IsCocompact := ⟨⟨hcomp⟩⟩
    exact ⟨(⟨⟨fun x ↦ ⟨x.val.val, x.property⟩, fun y ↦ ⟨⟨y.val, trivial⟩, y.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩,
      (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _,
      (continuous_subtypeVal.subtype_mk _).subtype_mk _⟩ :
      ↥((euclideanIntLattice d).subgroupOf (⊤ : Subgroup _)) ≃ₜ
        ↥(euclideanIntLattice d)).discreteTopology_iff.mpr inferInstance⟩
  have _ : IsLieAbelian (LeftInvariantDerivation (𝓡 d)
      (Multiplicative (EuclideanSpace ℝ (Fin d)))) := TauCeti.Lie.isLieAbelian_of_isMulCommutative
  have hbij_exp : Function.Bijective
      (lieExp (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))) := by
    let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d)))
    rw [show lieExp (I := 𝓡 d) (G := Multiplicative (EuclideanSpace ℝ (Fin d))) =
        Multiplicative.ofAdd ∘ e from funext fun X ↦ by
      have h := lieExp_euclidean_eq (e X); rwa [e.symm_apply_apply] at h]
    exact Multiplicative.ofAdd.bijective.comp e.bijective
  have hbij_coord : Function.Bijective (malcevCoordInv (euclideanMalcevBasis d)) := by
    rw [show malcevCoordInv (euclideanMalcevBasis d) =
        Multiplicative.ofAdd ∘ WithLp.toLp 2 from funext malcevCoordInv_euclideanMalcevBasis]
    exact Multiplicative.ofAdd.bijective.comp (WithLp.equiv 2 (Fin d → ℝ)).symm.bijective
  refine ⟨hs, hd, inferInstanceAs (ConnectedSpace (EuclideanSpace ℝ (Fin d))), hsc, hfil,
    by simp [Group.hasFiltrationDegree_iff], fun i ↦ by
      dsimp only [F]; split_ifs; exacts [isClosed_univ, isClosed_singleton],
    hnilLat, hsubLat, inferInstance,
    fun _ _ _ _ _ ↦ by rw [trivial_lie_zero]; exact Submodule.zero_mem _,
    fun i _ ↦ if his : i ≤ s then ⟨d, le_rfl, by simp [his, hbij_exp.2.range_eq]⟩
      else ⟨0, Nat.zero_le d, by simp [his]⟩,
    hbij_exp, hbij_coord, ?_, fun x y z ↦ ?_, fun r a b ↦ ?_⟩
  · ext g; simp only [SetLike.mem_coe, mem_euclideanIntLattice_iff, Set.mem_image, Set.mem_range]
    refine ⟨fun hg ↦ ?_, fun ⟨_, ⟨k, hk⟩, hgt⟩ i ↦ ?_⟩
    · choose k hk using hg; refine ⟨fun r ↦ (k r : ℝ), ⟨k, rfl⟩, ?_⟩
      rw [malcevCoordInv_euclideanMalcevBasis]; apply Multiplicative.toAdd.injective
      ext i; simp [hk i]
    · rw [← hgt, ← hk, malcevCoordInv_euclideanMalcevBasis]; exact ⟨k i, by simp⟩
  · change dist (Multiplicative.toAdd x + Multiplicative.toAdd z)
        (Multiplicative.toAdd y + Multiplicative.toAdd z) =
      dist (Multiplicative.toAdd x) (Multiplicative.toAdd y)
    exact dist_add_right _ _ _
  · rw [euclideanMalcevBasis_apply, ← map_smul, ← map_smul, lieExp_euclidean_eq,
      lieExp_euclidean_eq]
    change dist (a • EuclideanSpace.single r (1 : ℝ))
        (b • EuclideanSpace.single r (1 : ℝ)) ≤ |a - b|
    rw [dist_eq_norm, ← sub_smul, norm_smul, PiLp.norm_single 2 (fun _ : Fin d ↦ ℝ),
      Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]

/-- The $d$-dimensional Euclidean torus has Malcev complexity at most $\max(d, 2)$ for $1 \le s$
and $1 \le d$. -/
theorem hasMalcevComplexityAtMost_euclideanTorus {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    HasMalcevComplexityAtMost s
      (fun n : ℕ ↦
        if n ≤ s then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin d)))) else ⊥)
      (euclideanIntLattice d) (euclideanMalcevBasis d) (max (d : ℝ) 2) := by
  have _ : IsLieAbelian (LeftInvariantDerivation (𝓡 d)
      (Multiplicative (EuclideanSpace ℝ (Fin d)))) := TauCeti.Lie.isLieAbelian_of_isMulCommutative
  refine ⟨isAdaptedMalcevBasis_euclideanTorus hs hd, le_max_right _ _, le_max_left _ _,
    fun _ _ _ ↦ ⟨fun _ ↦ by simp [trivial_lie_zero], fun _ ↦
      ⟨0, by simp [trivial_lie_zero],
        (by norm_num : |((0 : ℚ).num : ℝ)| ≤ 2).trans (le_max_right _ _),
        (by norm_num : ((0 : ℚ).den : ℝ) ≤ 2).trans (le_max_right _ _)⟩⟩⟩

/-- Horizontal character $\eta_k(x) = \sum_i k_i x_i \bmod 1$ on
`Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
def euclideanHorizChar (d : ℕ) (k : Fin d → ℤ)
    (g : Multiplicative (EuclideanSpace ℝ (Fin d))) : AddCircle (1 : ℝ) :=
  QuotientAddGroup.mk (∑ i : Fin d, (k i : ℝ) * (Multiplicative.toAdd g).ofLp i)

@[simp, grind =] lemma euclideanHorizChar_def (d : ℕ) (k : Fin d → ℤ)
    (g : Multiplicative (EuclideanSpace ℝ (Fin d))) :
    euclideanHorizChar d k g =
      QuotientAddGroup.mk (∑ i : Fin d, (k i : ℝ) * (Multiplicative.toAdd g).ofLp i) := rfl

/-- Classification of horizontal characters on $(\mathbb{R}^d, \mathbb{Z}^d)$: $\eta$ is a
horizontal character iff $\eta = \eta_k$ for some $k \in \mathbb{Z}^d$. -/
theorem isHorizontalCharacter_euclideanIntLattice_iff {d : ℕ}
    (η : Multiplicative (EuclideanSpace ℝ (Fin d)) → AddCircle (1 : ℝ)) :
    IsHorizontalCharacter (euclideanIntLattice d) η ↔
      ∃ k : Fin d → ℤ, η = euclideanHorizChar d k := by
  refine ⟨fun hη ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨0, funext fun g ↦ by
        have hg1 : g = 1 := Subsingleton.elim g 1; simpa [hg1] using hη.map_one⟩
    · obtain ⟨k, hk⟩ := exists_isMalcevCharFreq_of_isHorizontalCharacter
        (isAdaptedMalcevBasis_euclideanTorus (s := 1) le_rfl hd) hη
      refine ⟨k, funext fun g ↦ ?_⟩
      conv_lhs =>
        rw [show g = malcevCoordInv (euclideanMalcevBasis d) (Multiplicative.toAdd g).ofLp by simp,
          hk]
      rfl
  · rintro ⟨k, rfl⟩
    refine ⟨continuous_quotient_mk'.comp (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_toAdd))),
      fun _ _ ↦ by simp [toAdd_mul, mul_add, Finset.sum_add_distrib, QuotientAddGroup.mk_add],
      fun _ hγ ↦ ?_⟩
    rw [euclideanHorizChar_def, ← QuotientAddGroup.mk_zero, AddCircle.mk_one_eq_mk_iff]
    choose m hm using hγ; exact ⟨∑ i : Fin d, k i * m i, by simp [hm]⟩

@[simp] theorem malcevCharModulus_euclideanHorizChar {d : ℕ} (k : Fin d → ℤ) :
    malcevCharModulus (euclideanMalcevBasis d) (euclideanHorizChar d k) =
      Finset.univ.sup fun i : Fin d ↦ (k i).natAbs :=
  malcevCharModulus_of_isMalcevCharFreq fun _ ↦ by simp

/-- Vector binomial polynomial sequence $P(n) = \sum_{j=0}^s \binom{n}{j}\alpha_j$ in
`Multiplicative (EuclideanSpace ℝ (Fin d))`. -/
def euclideanBinomPoly (s d : ℕ) (α : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℤ) :
    Multiplicative (EuclideanSpace ℝ (Fin d)) :=
  Multiplicative.ofAdd (∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j)

lemma euclideanBinomPoly_def (s d : ℕ) (α : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℤ) :
    euclideanBinomPoly s d α n =
      Multiplicative.ofAdd (∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j) := rfl

@[simp, grind =] theorem toAdd_euclideanBinomPoly (s d : ℕ)
    (α : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℤ) :
    Multiplicative.toAdd (euclideanBinomPoly s d α n) =
      ∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j := rfl

@[simp] theorem euclideanBinomPoly_zero (s d : ℕ) (n : ℤ) :
    euclideanBinomPoly s d (0 : ℕ → EuclideanSpace ℝ (Fin d)) n = 1 := by
  simp [euclideanBinomPoly_def]

/-- Every degree-$s$ vector binomial polynomial belongs to `Group.IsPolySeq` for the constant
degree-$s$ abelian filtration on $\mathbb{R}^d$. -/
theorem isPolySeq_euclideanBinomPoly (s d : ℕ) (α : ℕ → EuclideanSpace ℝ (Fin d)) :
    Group.IsPolySeq
      (fun n : ℕ ↦
        if n ≤ s then (⊤ : Subgroup (Multiplicative (EuclideanSpace ℝ (Fin d)))) else ⊥)
      (euclideanBinomPoly s d α) := by
  have hderiv : ∀ (hs : List ℤ) (m : ℕ) (β : ℕ → EuclideanSpace ℝ (Fin d)),
      m < hs.length → ∀ n : ℤ, Group.iterDiscreteMulDeriv hs (euclideanBinomPoly m d β) n = 1 := by
    intro hs; induction hs with
    | nil => intro _ _ h; simp at h
    | cons h tl ih =>
      intro m β hm n; rw [Group.iterDiscreteMulDeriv_cons]
      cases m with
      | zero =>
        rw [show Group.discreteMulDeriv h (euclideanBinomPoly 0 d β) = 1 from
          funext fun k ↦ by simp [Group.discreteMulDeriv_apply, euclideanBinomPoly_def],
          Group.iterDiscreteMulDeriv_one]; rfl
      | succ m =>
        let β' : ℕ → EuclideanSpace ℝ (Fin d) :=
          fun i ↦ ∑ j ∈ Finset.range (m + 2), if i < j then Ring.choose h (j - i) • β j else 0
        rw [show Group.discreteMulDeriv h (euclideanBinomPoly (m + 1) d β) =
            euclideanBinomPoly m d β' from by
          funext k; apply Multiplicative.toAdd.injective
          simp only [Group.discreteMulDeriv_apply, toAdd_mul, toAdd_inv, toAdd_euclideanBinomPoly,
            β', Finset.smul_sum, smul_ite, smul_zero]
          rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← sub_smul, Ring.add_choose_eq j (Commute.all k h),
            Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ Ring.choose k a *
              Ring.choose h b), Finset.sum_range_succ, Nat.sub_self, Ring.choose_zero_right,
            mul_one, add_sub_cancel_right, Finset.sum_smul,
            ← Finset.sum_filter (s := Finset.range (m + 1)) (p := (· < j)),
            show (Finset.range (m + 1)).filter (· < j) = Finset.range j by
              ext i; simp only [Finset.mem_filter, Finset.mem_range]; have := Finset.mem_range.mp hj
              omega]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_smul]]
        exact ih m β' (by simp at hm; omega) n
  rw [Group.isPolySeq_iff]; intro hs n; by_cases hle : hs.length ≤ s
  · simp [hle]
  · simp only [hle, ↓reduceIte, Subgroup.mem_bot]; exact hderiv hs s α (by omega) n

/-- Composing `euclideanHorizChar d k` with `euclideanBinomPoly s d α` yields a degree-$s$
binomial phase polynomial on `AddCircle 1`. -/
theorem euclideanHorizChar_comp_euclideanBinomPoly (s d : ℕ) (k : Fin d → ℤ)
    (α : ℕ → EuclideanSpace ℝ (Fin d)) :
    euclideanHorizChar d k ∘ euclideanBinomPoly s d α =
      AddCircle.binomPoly s (fun j ↦ (∑ i : Fin d, (k i : ℝ) * (α j).ofLp i : ℝ)) := by
  funext n
  simp only [Function.comp_apply, euclideanHorizChar_def, toAdd_euclideanBinomPoly,
    AddCircle.binomPoly_def, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, ← QuotientAddGroup.mk_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.mul_apply, Pi.intCast_apply]; ring

end EuclideanTorusModel

end QuotientGroup
