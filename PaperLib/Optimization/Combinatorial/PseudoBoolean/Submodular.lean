module

public import PaperLib.Optimization.Combinatorial.LovaszExtension
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Basic

import Mathlib.Analysis.Convex.Jensen

/-!
# Pseudo-Boolean Submodularity, Quadratic Sign Equivalence, and Lovász Linear Overestimation

This module develops (under standard Lean axioms) lattice supermodularity and modularity, the
support-indicator lattice transfer between $\{0, 1\}^\iota$ and $\mathrm{Finset}\,\iota$,
second-order discrete derivatives of multilinear pseudo-Boolean polynomials, the Crama–Hammer
nonlinear sign criteria, the Nemhauser–Wolsey–Fisher quadratic sign equivalence and
Billionnet–Minoux cubic separation, and Lovász greedy permutation overestimation with its
submodular NNS reduction of binary polynomial optimization (BPO).

## Main definitions

- `PaperLib.Optimization.PseudoBoolean.IsSupermodular`,
  `PaperLib.Optimization.PseudoBoolean.IsModularFn`: lattice supermodularity and modularity.
- `PaperLib.Optimization.PseudoBoolean.toSetFn`,
  `PaperLib.Optimization.PseudoBoolean.ofSetFn`: support-indicator transfer maps between
  pseudo-Boolean functions on $(\iota \to \mathrm{Bool})$ and set functions on `Finset ι`.
- `PaperLib.Optimization.PseudoBoolean.secondDiff`: second-order discrete derivative of a
  multilinear pseudo-Boolean polynomial.
- `PaperLib.Optimization.PseudoBoolean.billionnetMinouxCubic`: the Billionnet–Minoux cubic
  submodular polynomial failing `IsNNS`.
- `PaperLib.Optimization.PseudoBoolean.lovaszGreedyForm`,
  `PaperLib.Optimization.PseudoBoolean.lovaszGreedyPoly`: Lovász greedy linear overestimator
  form and homogeneous linear polynomial.

## Main results

- `PaperLib.Optimization.PseudoBoolean.isModularFn_iff_isSubmodular_and_isSupermodular`,
  `PaperLib.Optimization.PseudoBoolean.isSupermodular_neg_iff`,
  `PaperLib.Optimization.PseudoBoolean.isSubmodular_neg_iff`: modularity characterization and
  negation duality with `TauCeti.IsSubmodular`.
- `PaperLib.Optimization.PseudoBoolean.boolSupport_sup`,
  `PaperLib.Optimization.PseudoBoolean.boolSupport_inf`,
  `PaperLib.Optimization.PseudoBoolean.isSubmodular_toSetFn_iff`,
  `PaperLib.Optimization.PseudoBoolean.isSupermodular_toSetFn_iff`,
  `PaperLib.Optimization.PseudoBoolean.isModularFn_toSetFn_iff`: support-indicator lattice
  transfer.
- `PaperLib.Optimization.PseudoBoolean.secondDiff_eq_sum_filter`,
  `PaperLib.Optimization.PseudoBoolean.secondDiff_const_false`,
  `PaperLib.Optimization.PseudoBoolean.isSubmodular_evalCube_iff_secondDiff_nonpos`,
  `PaperLib.Optimization.PseudoBoolean.isSupermodular_evalCube_iff_secondDiff_nonneg`,
  `PaperLib.Optimization.PseudoBoolean.isModularFn_evalCube_iff_isAffinePoly`: discrete second
  derivatives and modularity characterization.
- `PaperLib.Optimization.PseudoBoolean.IsAffinePoly.isModularFn_evalCube`,
  `PaperLib.Optimization.PseudoBoolean.subset_indicator_add_le`,
  `PaperLib.Optimization.PseudoBoolean.IsNNS.isSubmodular_evalCube`,
  `PaperLib.Optimization.PseudoBoolean.IsNPS.isSupermodular_evalCube`,
  `PaperLib.Optimization.PseudoBoolean.isSubmodular_evalCube_iff_isNNS_of_polyDegree_le_two`,
  `PaperLib.Optimization.PseudoBoolean.isSupermodular_evalCube_iff_isNPS_of_polyDegree_le_two`,
  `PaperLib.Optimization.PseudoBoolean.exists_submodular_not_isNNS_fin_three`: Crama–Hammer sign
  criteria, quadratic sign equivalence, and cubic separation.
- `PaperLib.Optimization.PseudoBoolean.lovaszExtension_neg`,
  `PaperLib.Optimization.PseudoBoolean.IsSupermodular.concaveOn_lovaszExtension`,
  `PaperLib.Optimization.PseudoBoolean.IsSupermodular.isLeast_lovaszGreedyForm`,
  `PaperLib.Optimization.PseudoBoolean.lovaszExtension_le_of_concaveOn_Icc`,
  `PaperLib.Optimization.PseudoBoolean.mem_binaryNonnegCone_iff_forall_add_lovaszGreedyPoly`,
  `PaperLib.Optimization.PseudoBoolean.isGreatest_bpoDual_add_lovaszGreedyPoly`: Lovász greedy
  linear overestimation and submodular NNS BPO reduction.

## References

- Endre Boros and Peter L. Hammer, *Pseudo-Boolean optimization*, Discrete Applied Mathematics
  123 (2002), no. 1–3, 155–225, `doi:10.1016/s0166-218x(01)00341-9`.
- George L. Nemhauser, Laurence A. Wolsey, and Marshall L. Fisher, *An analysis of approximations
  for maximizing submodular set functions — I*, Mathematical Programming 14 (1978), 265–294,
  `doi:10.1007/bf01588971`.
- Alain Billionnet and Michel Minoux, *Maximizing a supermodular pseudoboolean function: A
  polynomial algorithm for supermodular cubic functions*, Discrete Applied Mathematics 12 (1985),
  no. 1, 1–11, `doi:10.1016/0166-218x(85)90035-6`.
- László Lovász, *Submodular functions and convexity*, in *Mathematical Programming: The State of
  the Art*, Springer, 1983, pp. 235–257, `doi:10.1007/978-3-642-68874-4_10`.
- Yves Crama and Peter L. Hammer, *Boolean Functions: Theory, Algorithms, and Applications*,
  Cambridge University Press, 2011, `doi:10.1017/cbo9780511852008`.
- Satoru Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete
  Mathematics, vol. 58, Elsevier, 2005, `doi:10.1016/s0167-5060(05)x8001-3`.
* Liding Xu, Leo Liberti, *Relaxations for binary polynomial optimization via signed
  certificates*, arXiv:2405.13447 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Optimization.PseudoBoolean

/-! ### Lattice Supermodularity, Modularity, and Negation Duality -/

section LatticeModularity

variable {K L M R : Type*}

/-- A function on a lattice is *supermodular* if $f(a) + f(b) \le f(a \sqcup b) + f(a \sqcap b)$ for
all $a, b \in L$. -/
@[expose] def IsSupermodular [Add K] [LE K] [Lattice L] (f : L → K) : Prop :=
  ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b)

lemma isSupermodular_def [Add K] [LE K] [Lattice L] (f : L → K) :
    IsSupermodular f = ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b) := rfl

@[grind =] lemma isSupermodular_iff [Add K] [LE K] [Lattice L] {f : L → K} :
    IsSupermodular f ↔ ∀ a b, f a + f b ≤ f (a ⊔ b) + f (a ⊓ b) := Iff.rfl

protected lemma IsSupermodular.apply [Add K] [LE K] [Lattice L] {f : L → K}
    (hf : IsSupermodular f) (a b : L) : f a + f b ≤ f (a ⊔ b) + f (a ⊓ b) := hf a b

lemma isSupermodular_const [Add K] [Preorder K] [Lattice L] (c : K) :
    IsSupermodular (fun _ : L ↦ c) := fun _ _ ↦ le_rfl

lemma IsSupermodular.add [AddCommMonoid K] [Preorder K] [IsOrderedAddMonoid K] [Lattice L]
    {f g : L → K} (hf : IsSupermodular f) (hg : IsSupermodular g) :
    IsSupermodular (f + g) := fun a b ↦ by
  dsimp only [Pi.add_apply]
  calc
    (f a + g a) + (f b + g b) = (f a + f b) + (g a + g b) := by ac_rfl
    _ ≤ (f (a ⊔ b) + f (a ⊓ b)) + (g (a ⊔ b) + g (a ⊓ b)) := add_le_add (hf a b) (hg a b)
    _ = (f (a ⊔ b) + g (a ⊔ b)) + (f (a ⊓ b) + g (a ⊓ b)) := by ac_rfl

lemma IsSupermodular.smul_of_nonneg [Lattice L] [Zero R] [Preorder R] [AddCommMonoid K]
    [Preorder K] [DistribSMul R K] [PosSMulMono R K] {f : L → K} (hf : IsSupermodular f)
    {c : R} (hc : 0 ≤ c) : IsSupermodular (c • f) := fun a b ↦ by
  dsimp only [Pi.smul_apply]; rw [← smul_add, ← smul_add]
  exact smul_le_smul_of_nonneg_left (hf a b) hc

lemma IsSupermodular.comp_latticeHom [Add K] [LE K] [Lattice L] [Lattice M] {f : L → K}
    (hf : IsSupermodular f) (g : LatticeHom M L) : IsSupermodular (f ∘ g) := fun a b ↦ by
  simpa only [Function.comp_apply, map_sup, map_inf] using hf (g a) (g b)

/-- A function on a lattice is *modular* if $f(a \sqcup b) + f(a \sqcap b) = f(a) + f(b)$ for all
$a, b \in L$. -/
@[expose] def IsModularFn [Add K] [Lattice L] (f : L → K) : Prop :=
  ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b

lemma isModularFn_def [Add K] [Lattice L] (f : L → K) :
    IsModularFn f = ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b := rfl

@[grind =] lemma isModularFn_iff [Add K] [Lattice L] {f : L → K} :
    IsModularFn f ↔ ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b := Iff.rfl

protected lemma IsModularFn.apply [Add K] [Lattice L] {f : L → K}
    (hf : IsModularFn f) (a b : L) : f (a ⊔ b) + f (a ⊓ b) = f a + f b := hf a b

lemma isModularFn_const [Add K] [Lattice L] (c : K) : IsModularFn (fun _ : L ↦ c) := fun _ _ ↦ rfl

lemma IsModularFn.add [AddCommMonoid K] [Lattice L] {f g : L → K}
    (hf : IsModularFn f) (hg : IsModularFn g) : IsModularFn (f + g) := fun a b ↦ by
  dsimp only [Pi.add_apply]
  calc
    (f (a ⊔ b) + g (a ⊔ b)) + (f (a ⊓ b) + g (a ⊓ b)) =
        (f (a ⊔ b) + f (a ⊓ b)) + (g (a ⊔ b) + g (a ⊓ b)) := by ac_rfl
    _ = (f a + f b) + (g a + g b) := by rw [hf a b, hg a b]
    _ = (f a + g a) + (f b + g b) := by ac_rfl

lemma IsModularFn.neg [AddCommGroup K] [Lattice L] {f : L → K} (hf : IsModularFn f) :
    IsModularFn (-f) := fun a b ↦ by dsimp only [Pi.neg_apply]; rw [← neg_add, ← neg_add, hf a b]

lemma IsModularFn.sub [AddCommGroup K] [Lattice L] {f g : L → K}
    (hf : IsModularFn f) (hg : IsModularFn g) : IsModularFn (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

lemma IsModularFn.smul [AddCommMonoid K] [DistribSMul R K] [Lattice L]
    (c : R) {f : L → K} (hf : IsModularFn f) : IsModularFn (c • f) := fun a b ↦ by
  dsimp only [Pi.smul_apply]; rw [← smul_add, hf a b, smul_add]

lemma IsModularFn.comp_latticeHom [Add K] [Lattice L] [Lattice M] {f : L → K}
    (hf : IsModularFn f) (g : LatticeHom M L) : IsModularFn (f ∘ g) := fun a b ↦ by
  simpa only [Function.comp_apply, map_sup, map_inf] using hf (g a) (g b)

lemma IsModularFn.isSubmodular [Add K] [Preorder K] [Lattice L] {f : L → K}
    (hf : IsModularFn f) : TauCeti.IsSubmodular f :=
  (TauCeti.isSubmodular_def f).mpr fun a b ↦ (hf a b).le

lemma IsModularFn.isSupermodular [Add K] [Preorder K] [Lattice L] {f : L → K}
    (hf : IsModularFn f) : IsSupermodular f := fun a b ↦ (hf a b).ge

/-- Over a partially ordered codomain, modularity is equivalent to simultaneous submodularity and
supermodularity. -/
theorem isModularFn_iff_isSubmodular_and_isSupermodular [Add K] [PartialOrder K] [Lattice L]
    {f : L → K} : IsModularFn f ↔ TauCeti.IsSubmodular f ∧ IsSupermodular f :=
  ⟨fun hf ↦ ⟨hf.isSubmodular, hf.isSupermodular⟩,
    fun ⟨hsub, hsup⟩ a b ↦ le_antisymm (hsub.apply a b) (hsup a b)⟩

/-- Over an ordered abelian group, $-f$ is supermodular if and only if $f$ is submodular. -/
@[grind =]
theorem isSupermodular_neg_iff [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] [Lattice L]
    {f : L → K} : IsSupermodular (-f) ↔ TauCeti.IsSubmodular f := by
  rw [isSupermodular_iff, TauCeti.isSubmodular_def]
  exact forall₂_congr fun a b ↦ by
    dsimp only [Pi.neg_apply]; rw [← neg_add, ← neg_add, neg_le_neg_iff]

/-- Over an ordered abelian group, $-f$ is submodular if and only if $f$ is supermodular. -/
@[grind =]
theorem isSubmodular_neg_iff [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K] [Lattice L]
    {f : L → K} : TauCeti.IsSubmodular (-f) ↔ IsSupermodular f := by
  rw [← isSupermodular_neg_iff, neg_neg]

/-- Positive witness on `Fin 2 → Bool`: $x \mapsto \rho(x_0 \wedge x_1)$ is supermodular and
neither submodular nor modular. -/
lemma exists_isSupermodular_and_not_isSubmodular_fin_two :
    ∃ h : (Fin 2 → Bool) → ℝ, IsSupermodular h ∧ ¬ TauCeti.IsSubmodular h ∧ ¬ IsModularFn h := by
  let h : (Fin 2 → Bool) → ℝ := fun x ↦ (x 0 && x 1).toReal
  have hsup : IsSupermodular h := fun a b ↦ by
    change (a 0 && a 1).toReal + (b 0 && b 1).toReal ≤
      ((a 0 ⊔ b 0) && (a 1 ⊔ b 1)).toReal + ((a 0 ⊓ b 0) && (a 1 ⊓ b 1)).toReal
    cases a 0 <;> cases a 1 <;> cases b 0 <;> cases b 1 <;> norm_num
  have hnsub : ¬ TauCeti.IsSubmodular h := fun hsub ↦ by
    have hbad := hsub.apply ![true, false] ![false, true]
    have h1 : (![true, false] ⊔ ![false, true] : Fin 2 → Bool) 0 = true := rfl
    have h2 : (![true, false] ⊔ ![false, true] : Fin 2 → Bool) 1 = true := rfl
    have h3 : (![true, false] ⊓ ![false, true] : Fin 2 → Bool) 0 = false := rfl
    dsimp only [h] at hbad; rw [h1, h2, h3] at hbad; norm_num at hbad
  exact ⟨h, hsup, hnsub, fun hmod ↦ hnsub hmod.isSubmodular⟩

/-- Negative witness on `Fin 2 → Bool`: a submodular function that is not supermodular. -/
lemma exists_not_isSupermodular_fin_two :
    ∃ h : (Fin 2 → Bool) → ℝ, TauCeti.IsSubmodular h ∧ ¬ IsSupermodular h := by
  obtain ⟨h, hsup, hnsub, -⟩ := exists_isSupermodular_and_not_isSubmodular_fin_two
  exact ⟨-h, isSubmodular_neg_iff.mpr hsup, fun hsup' ↦ hnsub (isSupermodular_neg_iff.mp hsup')⟩

/-- Positive witness on `Fin 2 → Bool`: $x \mapsto \rho(x_0)$ is non-constant and modular. -/
lemma exists_isModularFn_fin_two :
    ∃ h : (Fin 2 → Bool) → ℝ, IsModularFn h ∧ h ![true, false] ≠ h ![false, false] := by
  refine ⟨fun x ↦ (x 0).toReal, fun a b ↦ ?_, by norm_num⟩
  change ((a 0 ⊔ b 0).toReal + (a 0 ⊓ b 0).toReal) = (a 0).toReal + (b 0).toReal
  cases a 0 <;> cases b 0 <;> norm_num

/-- Negative witness on `Fin 2 → Bool`: there exists a function failing modularity. -/
lemma exists_not_isModularFn_fin_two : ∃ h : (Fin 2 → Bool) → ℝ, ¬ IsModularFn h := by
  obtain ⟨h, -, -, hnmod⟩ := exists_isSupermodular_and_not_isSubmodular_fin_two
  exact ⟨h, hnmod⟩

end LatticeModularity

/-! ### Support-Indicator Lattice Isomorphism and Set-Function Transfer -/

section SetFnTransfer

variable {ι K : Type*}

/-- Associated set function $S \mapsto h(\mathbf{1}_S)$ on `Finset ι` of $h : (\iota \to
\mathrm{Bool}) \to K$. -/
@[expose] def toSetFn [DecidableEq ι] (h : (ι → Bool) → K) : Finset ι → K :=
  fun S ↦ h (fun i ↦ decide (i ∈ S))

lemma toSetFn_def [DecidableEq ι] (h : (ι → Bool) → K) :
    toSetFn h = fun S ↦ h (fun i ↦ decide (i ∈ S)) := rfl

@[simp, grind =] lemma toSetFn_apply [DecidableEq ι] (h : (ι → Bool) → K) (S : Finset ι) :
    toSetFn h S = h (fun i ↦ decide (i ∈ S)) := rfl

/-- Associated pseudo-Boolean function $x \mapsto g(S(x))$ of $g : \mathrm{Finset}\,\iota \to K$. -/
@[expose] def ofSetFn [Fintype ι] (g : Finset ι → K) : (ι → Bool) → K :=
  fun x ↦ g (BooleanFunction.boolSupport x)

lemma ofSetFn_def [Fintype ι] (g : Finset ι → K) :
    ofSetFn g = fun x ↦ g (BooleanFunction.boolSupport x) := rfl

@[simp, grind =] lemma ofSetFn_apply [Fintype ι] (g : Finset ι → K) (x : ι → Bool) :
    ofSetFn g x = g (BooleanFunction.boolSupport x) := rfl

private lemma boolSupport_decide_mem [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    BooleanFunction.boolSupport (fun i ↦ decide (i ∈ S)) = S :=
  (BooleanFunction.boolSupportOrderIso ι).right_inv S

private lemma decide_mem_boolSupport [Fintype ι] [DecidableEq ι] (x : ι → Bool) :
    (fun i ↦ decide (i ∈ BooleanFunction.boolSupport x)) = x :=
  (BooleanFunction.boolSupportOrderIso ι).left_inv x

/-- `toSetFn` is a left inverse to `ofSetFn` on finite index types. -/
@[simp, grind =] lemma toSetFn_ofSetFn [Fintype ι] [DecidableEq ι] (g : Finset ι → K) :
    toSetFn (ofSetFn g) = g :=
  funext fun S ↦ by rw [toSetFn_apply, ofSetFn_apply, boolSupport_decide_mem]

/-- `ofSetFn` is a left inverse to `toSetFn` on finite index types. -/
@[simp, grind =] lemma ofSetFn_toSetFn [Fintype ι] [DecidableEq ι] (h : (ι → Bool) → K) :
    ofSetFn (toSetFn h) = h :=
  funext fun x ↦ by rw [ofSetFn_apply, toSetFn_apply, decide_mem_boolSupport]

/-- Join preservation for Boolean support: $S(x \sqcup y) = S(x) \cup S(y)$. -/
@[simp, grind =] lemma boolSupport_sup [Fintype ι] [DecidableEq ι] (x y : ι → Bool) :
    BooleanFunction.boolSupport (x ⊔ y) =
      BooleanFunction.boolSupport x ∪ BooleanFunction.boolSupport y :=
  (BooleanFunction.boolSupportOrderIso ι).map_sup x y

/-- Meet preservation for Boolean support: $S(x \sqcap y) = S(x) \cap S(y)$. -/
@[simp, grind =] lemma boolSupport_inf [Fintype ι] [DecidableEq ι] (x y : ι → Bool) :
    BooleanFunction.boolSupport (x ⊓ y) =
      BooleanFunction.boolSupport x ∩ BooleanFunction.boolSupport y :=
  (BooleanFunction.boolSupportOrderIso ι).map_inf x y

private lemma decide_mem_union [DecidableEq ι] (S T : Finset ι) :
    (fun i ↦ decide (i ∈ S ∪ T)) = (fun i ↦ decide (i ∈ S)) ⊔ (fun i ↦ decide (i ∈ T)) := by
  ext i; change decide (i ∈ S ∪ T) = decide (i ∈ S) ⊔ decide (i ∈ T)
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

private lemma decide_mem_inter [DecidableEq ι] (S T : Finset ι) :
    (fun i ↦ decide (i ∈ S ∩ T)) = (fun i ↦ decide (i ∈ S)) ⊓ (fun i ↦ decide (i ∈ T)) := by
  ext i; change decide (i ∈ S ∩ T) = decide (i ∈ S) ⊓ decide (i ∈ T)
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT]

/-- Submodularity transfers across `toSetFn` on finite index types. -/
theorem isSubmodular_toSetFn_iff [Finite ι] [DecidableEq ι] [Add K] [LE K] {h : (ι → Bool) → K} :
    TauCeti.IsSubmodular (toSetFn h) ↔ TauCeti.IsSubmodular h := by
  cases nonempty_fintype ι; rw [TauCeti.isSubmodular_def, TauCeti.isSubmodular_def]
  refine ⟨fun hS x y ↦ ?_, fun hh S T ↦ ?_⟩
  · simpa only [toSetFn_apply, ← boolSupport_sup, ← boolSupport_inf, decide_mem_boolSupport] using
      hS (BooleanFunction.boolSupport x) (BooleanFunction.boolSupport y)
  · simpa only [toSetFn_apply, decide_mem_union, decide_mem_inter] using
      hh (fun i ↦ decide (i ∈ S)) (fun i ↦ decide (i ∈ T))

/-- Supermodularity transfers across `toSetFn` on finite index types. -/
theorem isSupermodular_toSetFn_iff [Finite ι] [DecidableEq ι] [Add K] [LE K] {h : (ι → Bool) → K} :
    IsSupermodular (toSetFn h) ↔ IsSupermodular h := by
  cases nonempty_fintype ι; rw [isSupermodular_iff, isSupermodular_iff]
  refine ⟨fun hS x y ↦ ?_, fun hh S T ↦ ?_⟩
  · simpa only [toSetFn_apply, ← boolSupport_sup, ← boolSupport_inf, decide_mem_boolSupport] using
      hS (BooleanFunction.boolSupport x) (BooleanFunction.boolSupport y)
  · simpa only [toSetFn_apply, decide_mem_union, decide_mem_inter] using
      hh (fun i ↦ decide (i ∈ S)) (fun i ↦ decide (i ∈ T))

/-- Modularity transfers across `toSetFn` on finite index types. -/
theorem isModularFn_toSetFn_iff [Finite ι] [DecidableEq ι] [Add K] {h : (ι → Bool) → K} :
    IsModularFn (toSetFn h) ↔ IsModularFn h := by
  cases nonempty_fintype ι; rw [isModularFn_iff, isModularFn_iff]
  refine ⟨fun hS x y ↦ ?_, fun hh S T ↦ ?_⟩
  · simpa only [toSetFn_apply, ← boolSupport_sup, ← boolSupport_inf, decide_mem_boolSupport] using
      hS (BooleanFunction.boolSupport x) (BooleanFunction.boolSupport y)
  · simpa only [toSetFn_apply, decide_mem_union, decide_mem_inter] using
      hh (fun i ↦ decide (i ∈ S)) (fun i ↦ decide (i ∈ T))

/-- Submodularity transfers across `ofSetFn` on finite index types. -/
theorem isSubmodular_ofSetFn_iff [Fintype ι] [DecidableEq ι] [Add K] [LE K] {g : Finset ι → K} :
    TauCeti.IsSubmodular (ofSetFn g) ↔ TauCeti.IsSubmodular g := by
  rw [← isSubmodular_toSetFn_iff, toSetFn_ofSetFn]

/-- Supermodularity transfers across `ofSetFn` on finite index types. -/
theorem isSupermodular_ofSetFn_iff [Fintype ι] [DecidableEq ι] [Add K] [LE K] {g : Finset ι → K} :
    IsSupermodular (ofSetFn g) ↔ IsSupermodular g := by
  rw [← isSupermodular_toSetFn_iff, toSetFn_ofSetFn]

/-- Modularity transfers across `ofSetFn` on finite index types. -/
theorem isModularFn_ofSetFn_iff [Fintype ι] [DecidableEq ι] [Add K] {g : Finset ι → K} :
    IsModularFn (ofSetFn g) ↔ IsModularFn g := by
  rw [← isModularFn_toSetFn_iff, toSetFn_ofSetFn]

end SetFnTransfer

/-! ### Second-Order Discrete Derivatives and Modularity Characterization -/

section SecondDiffDefs

variable {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]

/-- The second-order discrete derivative $\Delta_{ij} f(x) := f(x \sqcup e^i \sqcup e^j) + f(x) -
f(x \sqcup e^i) - f(x \sqcup e^j)$ of a multilinear pseudo-Boolean polynomial $f$. -/
@[expose] noncomputable def secondDiff (f : (ι → Bool) → R) (i j : ι) (x : ι → Bool) : R :=
  evalCube f (x ⊔ unitExp i ⊔ unitExp j) + evalCube f x -
    evalCube f (x ⊔ unitExp i) - evalCube f (x ⊔ unitExp j)

lemma secondDiff_def (f : (ι → Bool) → R) (i j : ι) (x : ι → Bool) :
    secondDiff f i j x = evalCube f (x ⊔ unitExp i ⊔ unitExp j) + evalCube f x -
      evalCube f (x ⊔ unitExp i) - evalCube f (x ⊔ unitExp j) := rfl

@[simp, grind =] lemma secondDiff_zero (i j : ι) (x : ι → Bool) :
    secondDiff (0 : (ι → Bool) → R) i j x = 0 := by simp [secondDiff_def]

lemma secondDiff_add (f g : (ι → Bool) → R) (i j : ι) (x : ι → Bool) :
    secondDiff (f + g) i j x = secondDiff f i j x + secondDiff g i j x := by
  simp only [secondDiff_def, evalCube_add]; ring

@[simp, grind =] lemma secondDiff_neg (f : (ι → Bool) → R) (i j : ι) (x : ι → Bool) :
    secondDiff (-f) i j x = -secondDiff f i j x := by simp only [secondDiff_def, evalCube_neg]; ring

lemma secondDiff_sub (f g : (ι → Bool) → R) (i j : ι) (x : ι → Bool) :
    secondDiff (f - g) i j x = secondDiff f i j x - secondDiff g i j x := by
  simp only [secondDiff_def, evalCube_sub]; ring

lemma secondDiff_smul (c : R) (f : (ι → Bool) → R) (i j : ι) (x : ι → Bool) :
    secondDiff (c • f) i j x = c * secondDiff f i j x := by
  simp only [secondDiff_def, evalCube_smul]; ring

lemma secondDiff_symm (f : (ι → Bool) → R) (i j : ι) (x : ι → Bool) :
    secondDiff f i j x = secondDiff f j i x := by
  simp only [secondDiff_def, sup_right_comm x (unitExp i) (unitExp j)]; ring

end SecondDiffDefs

section SecondDiffAndModular

private lemma le_iff_boolSupport_subset {ι : Type*} [Fintype ι] {α y : ι → Bool} :
    α ≤ y ↔ BooleanFunction.boolSupport α ⊆ BooleanFunction.boolSupport y := by
  classical exact ((BooleanFunction.boolSupportOrderIso ι).map_rel_iff).symm

/-- **Monomial Sum Formula for Second-Order Discrete Derivatives**: for $i \ne j$ and $x_i = x_j =
\mathrm{false}$, $\Delta_{ij} f(x)$ equals $\sum_{\{i,j\} \subseteq S(\alpha) \subseteq S(x) \cup
\{i,j\}} f_\alpha$. -/
theorem secondDiff_eq_sum_filter {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (f : (ι → Bool) → R) {i j : ι} (hij : i ≠ j) {x : ι → Bool}
    (hxi : x i = false) (hxj : x j = false) :
    secondDiff f i j x =
      ∑ α ∈ Finset.univ.filter (fun α ↦ i ∈ BooleanFunction.boolSupport α ∧
        j ∈ BooleanFunction.boolSupport α ∧
        BooleanFunction.boolSupport α ⊆ insert i (insert j (BooleanFunction.boolSupport x))),
        f α := by
  rw [secondDiff_def]
  simp only [evalCube_eq_sum, Finset.sum_filter, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hsi : BooleanFunction.boolSupport (x ⊔ unitExp i) =
      insert i (BooleanFunction.boolSupport x) := by
    rw [boolSupport_sup, boolSupport_unitExp, Finset.union_comm, Finset.singleton_union]
  have hsj : BooleanFunction.boolSupport (x ⊔ unitExp j) =
      insert j (BooleanFunction.boolSupport x) := by
    rw [boolSupport_sup, boolSupport_unitExp, Finset.union_comm, Finset.singleton_union]
  have hsij : BooleanFunction.boolSupport (x ⊔ unitExp i ⊔ unitExp j) =
      insert i (insert j (BooleanFunction.boolSupport x)) := by
    rw [boolSupport_sup, hsi, boolSupport_unitExp, Finset.union_comm, Finset.singleton_union,
      Finset.insert_comm]
  simp only [le_iff_boolSupport_subset, hsij, hsi, hsj]
  set A := BooleanFunction.boolSupport α
  set X := BooleanFunction.boolSupport x
  have hiX : i ∉ X := by simp [X, hxi]
  have hjX : j ∉ X := by simp [X, hxj]
  by_cases hsub : A ⊆ insert i (insert j X)
  · have hAU : ∀ {U : Finset ι}, X ⊆ U → (A ⊆ U ↔ (i ∈ A → i ∈ U) ∧ (j ∈ A → j ∈ U)) :=
      fun hXU ↦ ⟨fun h ↦ ⟨fun hi ↦ h hi, fun hj ↦ h hj⟩, fun ⟨hi, hj⟩ k hk ↦ by
        rcases Finset.mem_insert.mp (hsub hk) with hki | hk'
        · rw [hki] at hk ⊢; exact hi hk
        · rcases Finset.mem_insert.mp hk' with hkj | hkX
          · rw [hkj] at hk ⊢; exact hj hk
          · exact hXU hkX⟩
    simp only [hAU Finset.Subset.rfl, hAU (Finset.subset_insert i X),
      hAU (Finset.subset_insert j X)]
    by_cases hiA : i ∈ A <;> by_cases hjA : j ∈ A <;>
      simp [hsub, hiA, hjA, hiX, hjX, hij, hij.symm]
  · have hn : ∀ {U : Finset ι}, U ⊆ insert i (insert j X) → ¬ A ⊆ U :=
      fun hU h ↦ hsub (h.trans hU)
    rw [ite_eq_right hsub, ite_eq_right (hn ((Finset.subset_insert j X).trans
      (Finset.subset_insert i _))), ite_eq_right (hn (Finset.insert_comm i j X ▸
        Finset.subset_insert j _)), ite_eq_right (hn (Finset.subset_insert i _)),
      ite_eq_right (by tauto)]; ring

/-- At the all-`false` origin, $\Delta_{ij} f(0) = f_{e^i \sqcup e^j}$ for distinct $i, j$. -/
@[simp, grind =]
theorem secondDiff_const_false {ι R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (f : (ι → Bool) → R) {i j : ι} (hij : i ≠ j) :
    secondDiff f i j (fun _ ↦ false) = f (unitExp i ⊔ unitExp j) := by
  rw [secondDiff_eq_sum_filter f hij rfl rfl, BooleanFunction.boolSupport_const_false]
  refine Finset.sum_eq_single (unitExp i ⊔ unitExp j) (fun α hα hne ↦ ?_) (fun hnot ↦ ?_)
  · exfalso; rcases (Finset.mem_filter.mp hα).2 with ⟨hi, hj, hsub⟩; apply hne
    rw [← BooleanFunction.boolSupport_inj, boolSupport_sup, boolSupport_unitExp,
      boolSupport_unitExp]
    refine Finset.Subset.antisymm hsub fun k hk ↦ ?_
    rcases Finset.mem_union.mp hk with hk1 | hk2
    · exact Finset.mem_singleton.mp hk1 ▸ hi
    · exact Finset.mem_singleton.mp hk2 ▸ hj
  · exfalso; apply hnot; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩ <;> simp [boolSupport_sup, boolSupport_unitExp]

private lemma inf_sup_unitExp_eq {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    {x : ι → Bool} (hxi : x i = false) (hxj : x j = false) :
    (x ⊔ unitExp i) ⊓ (x ⊔ unitExp j) = x := by
  ext k; change (x k ⊔ unitExp i k) ⊓ (x k ⊔ unitExp j k) = x k
  by_cases hki : k = i
  · subst hki; simp [hxi, unitExp_of_ne hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hxj, unitExp_of_ne hij.symm]
    · simp [unitExp_of_ne hki, unitExp_of_ne hkj]

private lemma decide_mem_insert_eq_sup_unitExp {ι : Type*} [DecidableEq ι] (i : ι) (U : Finset ι) :
    (fun k ↦ decide (k ∈ insert i U)) = (fun k ↦ decide (k ∈ U)) ⊔ unitExp i := by
  ext k; change decide (k ∈ insert i U) = decide (k ∈ U) ⊔ unitExp i k
  by_cases hki : k = i <;> by_cases hkU : k ∈ U <;> simp [unitExp_def, hki, hkU]

/-- **Second-Order Derivative Characterization of Submodularity**: over a partially ordered
commutative ring with ordered addition, `evalCube f` is submodular if and only if
`secondDiff f i j x ≤ 0` for all $i \ne j$ and $x$ with $x_i = x_j = \mathrm{false}$. -/
theorem isSubmodular_evalCube_iff_secondDiff_nonpos {ι R : Type*} [DecidableEq ι] [Fintype ι]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] {f : (ι → Bool) → R} :
    TauCeti.IsSubmodular (evalCube f) ↔
      ∀ i j : ι, i ≠ j → ∀ x : ι → Bool, x i = false → x j = false → secondDiff f i j x ≤ 0 := by
  refine ⟨fun hf i j hij x hxi hxj ↦ ?_, fun hdiff ↦ ?_⟩
  · have hsub := hf.apply (x ⊔ unitExp i) (x ⊔ unitExp j)
    have hjoin : (x ⊔ unitExp i) ⊔ (x ⊔ unitExp j) = x ⊔ unitExp i ⊔ unitExp j := by ac_rfl
    rw [hjoin, inf_sup_unitExp_eq hij hxi hxj] at hsub
    rw [secondDiff_def, sub_sub]; exact sub_nonpos.mpr hsub
  · rw [← isSubmodular_toSetFn_iff, isSubmodular_iff_marginalReturn_antitone]
    intro S T hST j hjT
    have hstep : ∀ D : Finset ι, Disjoint S D → j ∉ S ∪ D →
        marginalReturn (toSetFn (evalCube f)) j (S ∪ D) ≤
          marginalReturn (toSetFn (evalCube f)) j S := fun D ↦ by
      induction D using Finset.induction_on with
      | empty => simp
      | @insert i D' hiD ih =>
        intro hdisj hjSD; rw [Finset.disjoint_insert_right] at hdisj
        rw [Finset.union_insert] at hjSD ⊢
        have hiU : i ∉ S ∪ D' := by simp [hdisj.1, hiD]
        have hjU : j ∉ S ∪ D' := fun h ↦ hjSD (Finset.mem_insert_of_mem h)
        have hij : i ≠ j := fun h ↦ hjSD (h ▸ Finset.mem_insert_self i _)
        set U := S ∪ D'
        set x : ι → Bool := fun k ↦ decide (k ∈ U)
        have hsd := hdiff i j hij x (decide_eq_false hiU) (decide_eq_false hjU)
        have heq : marginalReturn (toSetFn (evalCube f)) j (insert i U) -
            marginalReturn (toSetFn (evalCube f)) j U = secondDiff f i j x := by
          simp only [marginalReturn_def, toSetFn_apply, secondDiff_def]
          rw [Finset.insert_comm j i U, decide_mem_insert_eq_sup_unitExp i (insert j U),
            decide_mem_insert_eq_sup_unitExp j U, decide_mem_insert_eq_sup_unitExp i U]
          change (evalCube f ((x ⊔ unitExp j) ⊔ unitExp i) - evalCube f (x ⊔ unitExp i)) -
              (evalCube f (x ⊔ unitExp j) - evalCube f x) =
            evalCube f (x ⊔ unitExp i ⊔ unitExp j) + evalCube f x -
              evalCube f (x ⊔ unitExp i) - evalCube f (x ⊔ unitExp j)
          rw [sup_right_comm x (unitExp j) (unitExp i)]; ring
        exact (sub_nonpos.mp (heq.trans_le hsd)).trans (ih hdisj.2 hjU)
    simpa only [Finset.union_sdiff_of_subset hST] using
      hstep (T \ S) Finset.disjoint_sdiff (by simpa [Finset.union_sdiff_of_subset hST] using hjT)

/-- **Second-Order Derivative Characterization of Supermodularity**: over a partially ordered
commutative ring with ordered addition, `evalCube f` is supermodular if and only if
`0 ≤ secondDiff f i j x` for all $i \ne j$ and $x$ with $x_i = x_j = \mathrm{false}$. -/
theorem isSupermodular_evalCube_iff_secondDiff_nonneg {ι R : Type*} [DecidableEq ι] [Fintype ι]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R] {f : (ι → Bool) → R} :
    IsSupermodular (evalCube f) ↔
      ∀ i j : ι, i ≠ j → ∀ x : ι → Bool, x i = false → x j = false → 0 ≤ secondDiff f i j x := by
  have hneg : -evalCube f = evalCube (-f) := funext fun x ↦ (evalCube_neg f x).symm
  rw [← isSubmodular_neg_iff, hneg, isSubmodular_evalCube_iff_secondDiff_nonpos]
  exact forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦
    forall_congr' fun x ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ by
      rw [secondDiff_neg, neg_nonpos]

private lemma unitExp_le_iff {ι : Type*} [DecidableEq ι] {j : ι} {z : ι → Bool} :
    unitExp j ≤ z ↔ z j = true := by
  refine ⟨fun h ↦ ?_, fun hz i ↦ ?_⟩
  · have hj := h j; rw [unitExp_same] at hj
    cases hzj : z j
    · rw [hzj] at hj; exact False.elim ((by decide : ¬ (true ≤ false)) hj)
    · rfl
  · by_cases hij : i = j
    · subst hij; rw [hz]; exact Bool.le_true _
    · rw [unitExp_of_ne hij]; exact Bool.false_le _

/-- Every affine multilinear pseudo-Boolean polynomial over a commutative ring is modular on
$\{0, 1\}^\iota$. -/
theorem IsAffinePoly.isModularFn_evalCube {ι R : Type*} [Fintype ι] [CommRing R]
    {f : (ι → Bool) → R} (hf : IsAffinePoly f) : IsModularFn (evalCube f) := by
  classical
  intro x y; simp only [evalCube_eq_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hdeg2 : 2 ≤ monomialDeg α
  · simp [hf α hdeg2]
  · rcases (by omega : monomialDeg α = 0 ∨ monomialDeg α = 1) with h0 | h1
    · obtain rfl := monomialDeg_eq_zero_iff.mp h0
      simp [show ∀ z : ι → Bool, (fun _ : ι ↦ false) ≤ z from fun _ _ ↦ Bool.false_le _]
    · obtain ⟨j, rfl⟩ := mem_degSlice_one_one_iff_exists_unitExp.mp
        (mem_degSlice_iff.mpr ⟨h1.symm.le, h1.le⟩)
      simp only [unitExp_le_iff]
      have hxsup : (x ⊔ y) j = (x j ⊔ y j) := rfl
      have hxinf : (x ⊓ y) j = (x j ⊓ y j) := rfl
      rw [hxsup, hxinf]; cases x j <;> cases y j <;> simp [add_comm]

private lemma evalCube_const_false {ι R : Type*} [Fintype ι] [AddCommMonoid R]
    (f : (ι → Bool) → R) : evalCube f (fun _ ↦ false) = f (fun _ ↦ false) := by
  classical
  rw [evalCube_eq_sum]
  refine Finset.sum_eq_single (fun _ ↦ false) (fun α hα hne ↦ ?_) (fun hnot ↦ ?_)
  · exfalso; apply hne; ext i; have hi := (Finset.mem_filter.mp hα).2 i
    cases hαi : α i
    · rfl
    · rw [hαi] at hi; exact False.elim ((by decide : ¬ (true ≤ false)) hi)
  · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ ↦ Bool.false_le _⟩))

/-- **Modularity Characterization of Affine Pseudo-Boolean Polynomials**: over any commutative ring,
`evalCube f` is modular on $\{0, 1\}^\iota$ if and only if $f$ is affine ($\deg(f) \le 1$). -/
theorem isModularFn_evalCube_iff_isAffinePoly {ι R : Type*} [Fintype ι] [CommRing R]
    {f : (ι → Bool) → R} : IsModularFn (evalCube f) ↔ IsAffinePoly f := by
  refine ⟨fun hmod ↦ ?_, IsAffinePoly.isModularFn_evalCube⟩
  classical
  have hsd0 : ∀ {i j : ι}, i ≠ j → ∀ {x : ι → Bool}, x i = false → x j = false →
      secondDiff f i j x = 0 := fun {i j} hij {x} hxi hxj ↦ by
    have hmod_ij := hmod (x ⊔ unitExp i) (x ⊔ unitExp j)
    have hjoin : (x ⊔ unitExp i) ⊔ (x ⊔ unitExp j) = x ⊔ unitExp i ⊔ unitExp j := by ac_rfl
    rw [hjoin, inf_sup_unitExp_eq hij hxi hxj] at hmod_ij
    rw [secondDiff_def, sub_sub, hmod_ij, sub_self]
  have hall : ∀ m : ℕ, ∀ α : ι → Bool, monomialDeg α = m → 2 ≤ m → f α = 0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro α hm h2
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp
        (show 1 < (BooleanFunction.boolSupport α).card by rw [← monomialDeg_def, hm]; omega)
      let X := ((BooleanFunction.boolSupport α).erase i).erase j
      let x : ι → Bool := fun k ↦ decide (k ∈ X)
      have hxi : x i = false := decide_eq_false (by simp [X])
      have hxj : x j = false := decide_eq_false (Finset.notMem_erase j _)
      have hsupp : insert i (insert j (BooleanFunction.boolSupport x)) =
          BooleanFunction.boolSupport α := by
        rw [boolSupport_decide_mem, Finset.insert_erase (Finset.mem_erase.mpr ⟨hij.symm, hj⟩),
          Finset.insert_erase hi]
      have hsum := secondDiff_eq_sum_filter f hij hxi hxj
      rw [hsd0 hij hxi hxj, hsupp] at hsum
      refine (Finset.sum_eq_single α (fun β hβ hne ↦ ?_) (fun hnot ↦ ?_)).symm.trans hsum.symm
      · rcases (Finset.mem_filter.mp hβ).2 with ⟨hiβ, hjβ, hsubβ⟩
        have hssub : BooleanFunction.boolSupport β ⊂ BooleanFunction.boolSupport α :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsubβ, mt BooleanFunction.boolSupport_inj.mp hne⟩
        have hlt : monomialDeg β < m := hm ▸ Finset.card_lt_card hssub
        have h2β : 2 ≤ monomialDeg β := by
          rw [monomialDeg_def, ← Finset.card_pair hij]
          exact Finset.card_le_card (Finset.insert_subset hiβ (Finset.singleton_subset_iff.mpr hjβ))
        exact ih (monomialDeg β) hlt β rfl h2β
      · exact False.elim (hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_univ α, hi, hj, Finset.Subset.rfl⟩))
  exact fun α hα ↦ hall (monomialDeg α) α rfl hα

end SecondDiffAndModular

/-! ### Crama–Hammer Sign Criteria for Submodularity and Supermodularity -/

section CramaHammerSignCriteria

/-- Every affine pseudo-Boolean polynomial over a preordered commutative ring is submodular on
$\{0, 1\}^\iota$. -/
lemma IsAffinePoly.isSubmodular_evalCube {ι R : Type*} [Fintype ι] [CommRing R] [Preorder R]
    {f : (ι → Bool) → R} (hf : IsAffinePoly f) : TauCeti.IsSubmodular (evalCube f) :=
  hf.isModularFn_evalCube.isSubmodular

/-- Every affine pseudo-Boolean polynomial over a preordered commutative ring is supermodular on
$\{0, 1\}^\iota$. -/
lemma IsAffinePoly.isSupermodular_evalCube {ι R : Type*} [Fintype ι] [CommRing R] [Preorder R]
    {f : (ι → Bool) → R} (hf : IsAffinePoly f) : IsSupermodular (evalCube f) :=
  hf.isModularFn_evalCube.isSupermodular

/-- **Integer Subset-Containment Supermodularity**: for any finite sets $A, S, T$,
$\mathbf{1}_{A \subseteq S} + \mathbf{1}_{A \subseteq T} \le \mathbf{1}_{A \subseteq S \cup T} +
\mathbf{1}_{A \subseteq S \cap T}$ in $\mathbb{Z}$. -/
theorem subset_indicator_add_le {ι : Type*} [DecidableEq ι] (A S T : Finset ι) :
    (if A ⊆ S then (1 : ℤ) else 0) + (if A ⊆ T then 1 else 0) ≤
      (if A ⊆ S ∪ T then 1 else 0) + (if A ⊆ S ∩ T then 1 else 0) := by
  have hnonneg : ∀ P : Prop, [Decidable P] → (0 : ℤ) ≤ if P then 1 else 0 :=
    fun P _ ↦ by split_ifs <;> omega
  by_cases hS : A ⊆ S <;> by_cases hT : A ⊆ T
  · simp [hS, hT, hS.trans Finset.subset_union_left, Finset.subset_inter hS hT]
  · have hI := hnonneg (A ⊆ S ∩ T)
    simp only [hS, hT, hS.trans Finset.subset_union_left, ↓reduceIte, add_zero]; omega
  · have hI := hnonneg (A ⊆ S ∩ T)
    simp only [hS, hT, hT.trans Finset.subset_union_right, ↓reduceIte, zero_add]; omega
  · have hU := hnonneg (A ⊆ S ∪ T); have hI := hnonneg (A ⊆ S ∩ T)
    simp only [hS, hT, ↓reduceIte, add_zero]; omega

/-- The subset-containment indicator $S \mapsto \mathbf{1}_{A \subseteq S}$ into $\mathbb{Z}$ is
supermodular on `Finset ι` for every fixed $A$. -/
lemma isSupermodular_subset_indicator {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    IsSupermodular (fun S : Finset ι ↦ if A ⊆ S then (1 : ℤ) else 0) :=
  fun S T ↦ subset_indicator_add_le A S T

private lemma intCast_nonneg_of_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {m : ℤ} (hm : 0 ≤ m) : (0 : R) ≤ (m : R) := by
  rw [← Int.toNat_of_nonneg hm, Int.cast_natCast]; exact Nat.cast_nonneg m.toNat

/-- **Crama–Hammer Supermodularity Criterion (`IsNPS`)**: over any partially ordered commutative
ring, `IsNPS f` implies `IsSupermodular (evalCube f)`. -/
theorem IsNPS.isSupermodular_evalCube {ι R : Type*} [Fintype ι] [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {f : (ι → Bool) → R} (hf : IsNPS f) : IsSupermodular (evalCube f) := by
  classical
  let a := projSlice (degSlice (ι := ι) 0 1) f
  let p := projSlice (degSlice (ι := ι) 0 1)ᶜ f
  have hfp : f = a + p := (projSlice_add_projSlice_compl (degSlice (ι := ι) 0 1) f).symm
  have ha_aff : IsAffinePoly a := fun α hα ↦ projSlice_apply_of_notMem f (by simp; omega)
  have hp_nonneg : ∀ α : ι → Bool, 0 ≤ p α := fun α ↦ by
    dsimp only [p]; by_cases hmem : α ∈ (degSlice (ι := ι) 0 1)ᶜ
    · rw [projSlice_apply_of_mem f hmem]; rw [Finset.mem_compl, mem_degSlice_iff] at hmem
      exact hf α (by omega)
    · rw [projSlice_apply_of_notMem f hmem]
  have hp_sup : IsSupermodular (evalCube p) := fun x y ↦ by
    rw [← sub_nonneg]
    simp only [evalCube_eq_sum, Finset.sum_filter, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun α _ ↦ ?_
    let m : ℤ := (if α ≤ x ⊔ y then 1 else 0) + (if α ≤ x ⊓ y then 1 else 0) -
      ((if α ≤ x then 1 else 0) + (if α ≤ y then 1 else 0))
    have hm : 0 ≤ m := by
      dsimp only [m]; simp only [le_iff_boolSupport_subset, boolSupport_sup, boolSupport_inf,
        sub_nonneg]
      exact subset_indicator_add_le (BooleanFunction.boolSupport α)
        (BooleanFunction.boolSupport x) (BooleanFunction.boolSupport y)
    have hterm : ((if α ≤ x ⊔ y then p α else 0) + (if α ≤ x ⊓ y then p α else 0) -
        ((if α ≤ x then p α else 0) + (if α ≤ y then p α else 0))) = (m : R) * p α := by
      dsimp only [m]; by_cases h1 : α ≤ x ⊔ y <;> by_cases h2 : α ≤ x ⊓ y <;>
        by_cases h3 : α ≤ x <;> by_cases h4 : α ≤ y <;> simp [h1, h2, h3, h4] <;> ring
    rw [hterm]; exact mul_nonneg (intCast_nonneg_of_nonneg hm) (hp_nonneg α)
  have heval : evalCube f = evalCube a + evalCube p := by rw [hfp]; exact funext (evalCube_add a p)
  rw [heval]; exact ha_aff.isSupermodular_evalCube.add hp_sup

/-- **Crama–Hammer Submodularity Criterion (`IsNNS`)**: over any partially ordered commutative ring,
`IsNNS f` implies `TauCeti.IsSubmodular (evalCube f)`. -/
theorem IsNNS.isSubmodular_evalCube {ι R : Type*} [Fintype ι] [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {f : (ι → Bool) → R} (hf : IsNNS f) : TauCeti.IsSubmodular (evalCube f) := by
  have heq : -evalCube f = evalCube (-f) := funext fun x ↦ (evalCube_neg f x).symm
  rw [← isSupermodular_neg_iff, heq]
  exact (isNPS_neg_iff.mpr hf).isSupermodular_evalCube

end CramaHammerSignCriteria

/-! ### Nemhauser–Wolsey–Fisher Quadratic Equivalence and Billionnet–Minoux Cubic Separation -/

section QuadraticEquivalence

/-- **Nemhauser–Wolsey–Fisher Quadratic Submodularity Characterization**: over any partially ordered
commutative ring, if $\deg(f) \le 2$, then `evalCube f` is submodular if and only if `IsNNS f`. -/
theorem isSubmodular_evalCube_iff_isNNS_of_polyDegree_le_two {ι R : Type*} [Fintype ι] [CommRing R]
    [PartialOrder R] [IsOrderedRing R] {f : (ι → Bool) → R} (hdeg : polyDegree f ≤ 2) :
    TauCeti.IsSubmodular (evalCube f) ↔ IsNNS f := by
  refine ⟨fun hsub ↦ ?_, IsNNS.isSubmodular_evalCube⟩
  classical
  rw [isNNS_iff]; intro α hα
  by_cases hgt : 2 < monomialDeg α
  · rw [polyDegree_le_iff.mp hdeg α hgt]
  · obtain ⟨i, j, hij, hsupp⟩ := Finset.card_eq_two.mp
      (show (BooleanFunction.boolSupport α).card = 2 by rw [← monomialDeg_def]; omega)
    have hα_eq : α = unitExp i ⊔ unitExp j := by
      rw [← BooleanFunction.boolSupport_inj, hsupp, boolSupport_sup, boolSupport_unitExp,
        boolSupport_unitExp, Finset.singleton_union]
    rw [hα_eq, ← secondDiff_const_false f hij]
    exact isSubmodular_evalCube_iff_secondDiff_nonpos.mp hsub i j hij (fun _ ↦ false) rfl rfl

private lemma polyDegree_neg_eq {ι R : Type*} [Fintype ι] [AddCommGroup R]
    (f : (ι → Bool) → R) : polyDegree (-f) = polyDegree f := by
  have hle : ∀ g : (ι → Bool) → R, polyDegree (-g) ≤ polyDegree g := fun g ↦
    polyDegree_le_iff.mpr fun α hlt ↦ by simp [polyDegree_le_iff.mp le_rfl α hlt]
  have hle' := hle (-f); rw [neg_neg] at hle'
  exact le_antisymm (hle f) hle'

/-- **Nemhauser–Wolsey–Fisher Quadratic Supermodularity Characterization**: over any partially
ordered commutative ring, if $\deg(f) \le 2$, then `evalCube f` is supermodular if and only if
`IsNPS f`. -/
theorem isSupermodular_evalCube_iff_isNPS_of_polyDegree_le_two {ι R : Type*} [Fintype ι]
    [CommRing R] [PartialOrder R] [IsOrderedRing R] {f : (ι → Bool) → R}
    (hdeg : polyDegree f ≤ 2) : IsSupermodular (evalCube f) ↔ IsNPS f := by
  have heq : -evalCube f = evalCube (-f) := funext fun x ↦ (evalCube_neg f x).symm
  rw [← isSubmodular_neg_iff, heq,
    isSubmodular_evalCube_iff_isNNS_of_polyDegree_le_two ((polyDegree_neg_eq f).trans_le hdeg),
    isNNS_neg_iff]

end QuadraticEquivalence

section BillionnetMinoux

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- **Billionnet–Minoux Cubic Polynomial**: for indices $i_0, i_1, i_2 \in \iota$, the multilinear
polynomial $-x_{i_0} x_{i_1} - x_{i_0} x_{i_2} - x_{i_1} x_{i_2} + x_{i_0} x_{i_1} x_{i_2}$. -/
@[expose] def billionnetMinouxCubic (i₀ i₁ i₂ : ι) (α : ι → Bool) : R :=
  (if α = unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂ then 1 else 0) -
    (if α = unitExp i₀ ⊔ unitExp i₁ then 1 else 0) -
    (if α = unitExp i₀ ⊔ unitExp i₂ then 1 else 0) -
    (if α = unitExp i₁ ⊔ unitExp i₂ then 1 else 0)

lemma billionnetMinouxCubic_def (i₀ i₁ i₂ : ι) (α : ι → Bool) :
    billionnetMinouxCubic i₀ i₁ i₂ α =
      (if α = unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂ then (1 : R) else 0) -
        (if α = unitExp i₀ ⊔ unitExp i₁ then 1 else 0) -
        (if α = unitExp i₀ ⊔ unitExp i₂ then 1 else 0) -
        (if α = unitExp i₁ ⊔ unitExp i₂ then 1 else 0) := rfl

omit [CommRing R] in
private lemma monomialDeg_pair_unitExp {i j : ι} (hij : i ≠ j) :
    monomialDeg (unitExp i ⊔ unitExp j) = 2 := by
  rw [monomialDeg_def, boolSupport_sup, boolSupport_unitExp, boolSupport_unitExp,
    Finset.singleton_union, Finset.card_pair hij]

omit [CommRing R] in
private lemma monomialDeg_triple_unitExp {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) : monomialDeg (unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂) = 3 := by
  rw [monomialDeg_def, boolSupport_sup, boolSupport_sup, boolSupport_unitExp, boolSupport_unitExp,
    boolSupport_unitExp, Finset.singleton_union, Finset.union_comm, Finset.singleton_union,
    Finset.card_insert_of_notMem (by simp [h02.symm, h12.symm]), Finset.card_pair h01]

private lemma billionnetMinouxCubic_triple_apply {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) :
    billionnetMinouxCubic (R := R) i₀ i₁ i₂ (unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂) = 1 := by
  have hd3 := monomialDeg_triple_unitExp h01 h02 h12
  have hne01 : unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂ ≠ unitExp i₀ ⊔ unitExp i₁ := fun h ↦ by
    have := congr_arg monomialDeg h; rw [hd3, monomialDeg_pair_unitExp h01] at this; omega
  have hne02 : unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂ ≠ unitExp i₀ ⊔ unitExp i₂ := fun h ↦ by
    have := congr_arg monomialDeg h; rw [hd3, monomialDeg_pair_unitExp h02] at this; omega
  have hne12 : unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂ ≠ unitExp i₁ ⊔ unitExp i₂ := fun h ↦ by
    have := congr_arg monomialDeg h; rw [hd3, monomialDeg_pair_unitExp h12] at this; omega
  simp [billionnetMinouxCubic_def, hne01, hne02, hne12]

/-- Multilinear evaluation formula for `billionnetMinouxCubic` at $x : \iota \to R$ when
$i_0, i_1, i_2$ are pairwise distinct. -/
theorem evalReal_billionnetMinouxCubic {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) (x : ι → R) :
    evalReal (billionnetMinouxCubic i₀ i₁ i₂) x =
      -(x i₀ * x i₁) - x i₀ * x i₂ - x i₁ * x i₂ + x i₀ * x i₁ * x i₂ := by
  rw [evalReal_eq_sum]
  simp only [billionnetMinouxCubic_def, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hp_pair : ∀ {a b : ι}, a ≠ b →
      ∏ k ∈ BooleanFunction.boolSupport (unitExp a ⊔ unitExp b), x k = x a * x b :=
    fun hab ↦ by rw [boolSupport_sup, boolSupport_unitExp, boolSupport_unitExp,
      Finset.singleton_union, Finset.prod_pair hab]
  have hp_triple :
      ∏ k ∈ BooleanFunction.boolSupport (unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂), x k =
        x i₀ * x i₁ * x i₂ := by
    rw [boolSupport_sup, boolSupport_sup, boolSupport_unitExp, boolSupport_unitExp,
      boolSupport_unitExp, Finset.singleton_union, Finset.union_comm, Finset.singleton_union,
      Finset.prod_insert (by simp [h02.symm, h12.symm]), Finset.prod_pair h01]; ring
  rw [hp_triple, hp_pair h01, hp_pair h02, hp_pair h12]; ring

/-- Hypercube evaluation formula for `billionnetMinouxCubic` on $\{0, 1\}^\iota$. -/
theorem evalCube_billionnetMinouxCubic {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂)
    (h12 : i₁ ≠ i₂) (x : ι → Bool) :
    evalCube (billionnetMinouxCubic (R := R) i₀ i₁ i₂) x =
      -((if x i₀ then 1 else 0) * (if x i₁ then 1 else 0)) -
        (if x i₀ then 1 else 0) * (if x i₂ then 1 else 0) -
        (if x i₁ then 1 else 0) * (if x i₂ then 1 else 0) +
        (if x i₀ then 1 else 0) * (if x i₁ then 1 else 0) * (if x i₂ then 1 else 0) := by
  rw [← evalReal_boolIndicator, evalReal_billionnetMinouxCubic h01 h02 h12]

/-- Over any nontrivial commutative ring, `billionnetMinouxCubic` for distinct indices has
polynomial degree $3$. -/
theorem polyDegree_billionnetMinouxCubic [Nontrivial R] {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁)
    (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    polyDegree (billionnetMinouxCubic (R := R) i₀ i₁ i₂) = 3 := by
  refine le_antisymm (polyDegree_le_iff.mpr fun α hgt ↦ ?_) ?_
  · have hd3 := monomialDeg_triple_unitExp h01 h02 h12
    have hne3 : α ≠ unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂ := fun h ↦ by subst h; omega
    have hne01 : α ≠ unitExp i₀ ⊔ unitExp i₁ := fun h ↦ by
      subst h; rw [monomialDeg_pair_unitExp h01] at hgt; omega
    have hne02 : α ≠ unitExp i₀ ⊔ unitExp i₂ := fun h ↦ by
      subst h; rw [monomialDeg_pair_unitExp h02] at hgt; omega
    have hne12 : α ≠ unitExp i₁ ⊔ unitExp i₂ := fun h ↦ by
      subst h; rw [monomialDeg_pair_unitExp h12] at hgt; omega
    simp [billionnetMinouxCubic_def, hne3, hne01, hne02, hne12]
  · have hne0 : billionnetMinouxCubic (R := R) i₀ i₁ i₂
        (unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂) ≠ 0 := by
      rw [billionnetMinouxCubic_triple_apply h01 h02 h12]; exact one_ne_zero
    exact (monomialDeg_triple_unitExp h01 h02 h12) ▸ monomialDeg_le_polyDegree_of_ne_zero hne0

omit [Fintype ι] [DecidableEq ι] [CommRing R] in
private def bmCubicBoolInt (b₀ b₁ b₂ : Bool) : ℤ :=
  -((if b₀ then 1 else 0) * (if b₁ then 1 else 0)) -
    (if b₀ then 1 else 0) * (if b₂ then 1 else 0) -
    (if b₁ then 1 else 0) * (if b₂ then 1 else 0) +
    (if b₀ then 1 else 0) * (if b₁ then 1 else 0) * (if b₂ then 1 else 0)

omit [Fintype ι] [DecidableEq ι] [CommRing R] in
private lemma bmCubicBoolInt_submod (a₀ a₁ a₂ b₀ b₁ b₂ : Bool) :
    0 ≤ (bmCubicBoolInt a₀ a₁ a₂ + bmCubicBoolInt b₀ b₁ b₂) -
      (bmCubicBoolInt (a₀ ⊔ b₀) (a₁ ⊔ b₁) (a₂ ⊔ b₂) +
        bmCubicBoolInt (a₀ ⊓ b₀) (a₁ ⊓ b₁) (a₂ ⊓ b₂)) := by
  cases a₀ <;> cases a₁ <;> cases a₂ <;> cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

/-- Over any partially ordered commutative ring, `billionnetMinouxCubic` for distinct indices is
submodular on $\{0, 1\}^\iota$. -/
theorem isSubmodular_evalCube_billionnetMinouxCubic [PartialOrder R] [IsOrderedRing R]
    {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    TauCeti.IsSubmodular (evalCube (billionnetMinouxCubic (R := R) i₀ i₁ i₂)) := by
  rw [TauCeti.isSubmodular_def]; intro x y
  have hcast : ∀ z : ι → Bool, evalCube (billionnetMinouxCubic (R := R) i₀ i₁ i₂) z =
      (bmCubicBoolInt (z i₀) (z i₁) (z i₂) : R) := fun z ↦ by
    rw [evalCube_billionnetMinouxCubic h01 h02 h12]; dsimp only [bmCubicBoolInt]
    push_cast; cases z i₀ <;> cases z i₁ <;> cases z i₂ <;> simp
  rw [← sub_nonneg, hcast (x ⊔ y), hcast (x ⊓ y), hcast x, hcast y]
  change 0 ≤ ((bmCubicBoolInt (x i₀) (x i₁) (x i₂) : R) + bmCubicBoolInt (y i₀) (y i₁) (y i₂)) -
    (bmCubicBoolInt (x i₀ ⊔ y i₀) (x i₁ ⊔ y i₁) (x i₂ ⊔ y i₂) +
      bmCubicBoolInt (x i₀ ⊓ y i₀) (x i₁ ⊓ y i₁) (x i₂ ⊓ y i₂))
  exact_mod_cast intCast_nonneg_of_nonneg
    (bmCubicBoolInt_submod (x i₀) (x i₁) (x i₂) (y i₀) (y i₁) (y i₂))

/-- Over any nontrivial partially ordered commutative ring, `billionnetMinouxCubic` for distinct
indices fails `IsNNS`. -/
theorem not_isNNS_billionnetMinouxCubic [PartialOrder R] [IsOrderedRing R] [Nontrivial R]
    {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ¬ IsNNS (billionnetMinouxCubic (R := R) i₀ i₁ i₂) := fun hnns ↦ by
  have hle := hnns (unitExp i₀ ⊔ unitExp i₁ ⊔ unitExp i₂)
    (by rw [monomialDeg_triple_unitExp h01 h02 h12]; omega)
  rw [billionnetMinouxCubic_triple_apply h01 h02 h12] at hle
  exact not_lt_of_ge hle zero_lt_one

/-- Over any partially ordered commutative ring, `-billionnetMinouxCubic` for distinct indices is
supermodular on $\{0, 1\}^\iota$. -/
theorem isSupermodular_evalCube_neg_billionnetMinouxCubic [PartialOrder R] [IsOrderedRing R]
    {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    IsSupermodular (evalCube (-billionnetMinouxCubic (R := R) i₀ i₁ i₂)) := by
  have heq : evalCube (-billionnetMinouxCubic (R := R) i₀ i₁ i₂) =
      -evalCube (billionnetMinouxCubic (R := R) i₀ i₁ i₂) := funext (evalCube_neg _)
  rw [heq, isSupermodular_neg_iff]
  exact isSubmodular_evalCube_billionnetMinouxCubic h01 h02 h12

/-- Over any nontrivial partially ordered commutative ring, `-billionnetMinouxCubic` for distinct
indices fails `IsNPS`. -/
theorem not_isNPS_neg_billionnetMinouxCubic [PartialOrder R] [IsOrderedRing R] [Nontrivial R]
    {i₀ i₁ i₂ : ι} (h01 : i₀ ≠ i₁) (h02 : i₀ ≠ i₂) (h12 : i₁ ≠ i₂) :
    ¬ IsNPS (-billionnetMinouxCubic (R := R) i₀ i₁ i₂) :=
  mt isNPS_neg_iff.mp (not_isNNS_billionnetMinouxCubic h01 h02 h12)

end BillionnetMinoux

section BillionnetMinouxFinThree

/-- **Cubic Separation Witness on `Fin 3` over $\mathbb{R}$**: there exists a degree-$3$ real
pseudo-Boolean polynomial that is submodular on $\{0, 1\}^3$ yet not `IsNNS`. -/
theorem exists_submodular_not_isNNS_fin_three :
    ∃ f : (Fin 3 → Bool) → ℝ,
      polyDegree f = 3 ∧ TauCeti.IsSubmodular (evalCube f) ∧ ¬ IsNNS f :=
  ⟨billionnetMinouxCubic 0 1 2,
    polyDegree_billionnetMinouxCubic (by decide) (by decide) (by decide),
    isSubmodular_evalCube_billionnetMinouxCubic (by decide) (by decide) (by decide),
    not_isNNS_billionnetMinouxCubic (by decide) (by decide) (by decide)⟩

/-- **Cubic Separation Witness on `Fin 3` over $\mathbb{Z}$**: there exists a degree-$3$ integer
pseudo-Boolean polynomial that is submodular on $\{0, 1\}^3$ yet not `IsNNS`. -/
theorem exists_submodular_not_isNNS_fin_three_int :
    ∃ f : (Fin 3 → Bool) → ℤ,
      polyDegree f = 3 ∧ TauCeti.IsSubmodular (evalCube f) ∧ ¬ IsNNS f :=
  ⟨billionnetMinouxCubic 0 1 2,
    polyDegree_billionnetMinouxCubic (by decide) (by decide) (by decide),
    isSubmodular_evalCube_billionnetMinouxCubic (by decide) (by decide) (by decide),
    not_isNNS_billionnetMinouxCubic (by decide) (by decide) (by decide)⟩

/-- **Cubic Supermodular Separation Witness on `Fin 3` over $\mathbb{R}$**: there exists a
degree-$3$ real pseudo-Boolean polynomial that is supermodular on $\{0, 1\}^3$ yet not `IsNPS`. -/
theorem exists_supermodular_not_isNPS_fin_three :
    ∃ f : (Fin 3 → Bool) → ℝ,
      polyDegree f = 3 ∧ IsSupermodular (evalCube f) ∧ ¬ IsNPS f :=
  ⟨-billionnetMinouxCubic 0 1 2,
    (polyDegree_neg_eq _).trans
      (polyDegree_billionnetMinouxCubic (by decide) (by decide) (by decide)),
    isSupermodular_evalCube_neg_billionnetMinouxCubic (by decide) (by decide) (by decide),
    not_isNPS_neg_billionnetMinouxCubic (by decide) (by decide) (by decide)⟩

end BillionnetMinouxFinThree

/-! ### Lovász Extension and Greedy Permutation Overestimation of Supermodular Functions -/

section LovaszGeneral

/-- Negation equivariance of `lovaszExtension`: $\widehat{-g}(w) = -\hat{g}(w)$. -/
theorem lovaszExtension_neg {ι K : Type*} [Fintype ι] [CommRing K] [LinearOrder K]
    (g : Finset ι → K) (w : ι → K) :
    lovaszExtension (fun S ↦ -g S) w = -lovaszExtension g w := by
  have hsum : lovaszExtension (fun S ↦ g S + -g S) w = 0 := by
    simpa only [add_neg_cancel] using lovaszExtension_const_left (0 : K) w
  rw [lovaszExtension_add_left] at hsum; exact eq_neg_of_add_eq_zero_right hsum

/-- Binary agreement of `lovaszExtension`: when $g(\emptyset) = 0$, evaluating $\hat{g}$ at
`fun i ↦ (x i).toReal` recovers $g(S(x))$. -/
theorem lovaszExtension_toReal_eq_boolSupport {ι : Type*} [Fintype ι] {g : Finset ι → ℝ}
    (h0 : g ∅ = 0) (x : ι → Bool) :
    lovaszExtension g (fun i ↦ (x i).toReal) = g (BooleanFunction.boolSupport x) := by
  classical
  have hind : (fun i ↦ (x i).toReal) =
      fun i ↦ if i ∈ BooleanFunction.boolSupport x then (1 : ℝ) else 0 := by
    ext i; cases hx : x i <;> simp [hx]
  rw [hind, lovaszExtension_indicator_of_map_empty h0]

private lemma sum_sub_succ_fin {m : ℕ} (u : Fin (m + 1) → ℝ) :
    ∑ r : Fin m, (u r.castSucc - u r.succ) = u 0 - u (Fin.last m) := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    have hcongr : ∑ r : Fin d, (u r.castSucc.castSucc - u r.castSucc.succ) =
        ∑ r : Fin d, (u r.castSucc.castSucc - u r.succ.castSucc) :=
      Finset.sum_congr rfl fun r _ ↦ congr_arg (u r.castSucc.castSucc - u ·) (by ext; simp)
    rw [hcongr, ih (fun r ↦ u r.castSucc)]; simp only [Fin.castSucc_zero, Fin.succ_last]; ring

private lemma sum_sub_succ_mul_indicator_gt {n : ℕ} (s : Fin (n + 2) → ℝ) (i : Fin n) :
    ∑ k : Fin (n + 1), (s k.castSucc - s k.succ) * (if i.val < k.val then (1 : ℝ) else 0) =
      s i.succ.castSucc - s (Fin.last (n + 1)) := by
  let u : Fin (n + 2) → ℝ := fun r ↦ if i.val < r.val then s r else s i.succ.castSucc
  have hterm : ∀ k : Fin (n + 1),
      (s k.castSucc - s k.succ) * (if i.val < k.val then (1 : ℝ) else 0) =
        u k.castSucc - u k.succ := fun k ↦ by
    dsimp only [u]
    by_cases hlt : i.val < k.val
    · rw [ite_eq_left hlt, mul_one, ite_eq_left (by simpa using hlt),
        ite_eq_left (by simp; omega)]
    · rw [ite_eq_right hlt, mul_zero, ite_eq_right (by simpa using hlt)]
      by_cases heq : k.val = i.val
      · have hk : k.succ = i.succ.castSucc := by ext; simp [heq]
        rw [ite_eq_left (by simp; omega), hk, sub_self]
      · rw [ite_eq_right (by simp; omega), sub_self]
  simp_rw [hterm]; rw [sum_sub_succ_fin u]
  rw [show u 0 = s i.succ.castSucc from ite_eq_right (by simp),
    show u (Fin.last (n + 1)) = s (Fin.last (n + 1)) from ite_eq_left (by simp)]

/-- **Concave-Envelope Optimality of the Lovász Extension**: for any $g : \mathrm{Finset}\,\iota \to
\mathbb{R}$ with $g(\emptyset) = 0$ and any concave $\psi$ on $[0, 1]^\iota$ satisfying
$g(S(x)) \le \psi(\rho \circ x)$ on $\{0, 1\}^\iota$, one has $\hat{g}(y) \le \psi(y)$ for all
$y \in [0, 1]^\iota$. -/
theorem lovaszExtension_le_of_concaveOn_Icc {ι : Type*} [Fintype ι] {g : Finset ι → ℝ}
    (h0 : g ∅ = 0) {ψ : (ι → ℝ) → ℝ}
    (hψ_conc : ConcaveOn ℝ {y : ι → ℝ | ∀ i, y i ∈ Set.Icc 0 1} ψ)
    (hψ_ge : ∀ x : ι → Bool, g (BooleanFunction.boolSupport x) ≤ ψ (fun i ↦ (x i).toReal))
    {y : ι → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    lovaszExtension g y ≤ ψ y := by
  classical
  let n := Fintype.card ι
  obtain ⟨σ, hyσ⟩ := exists_equiv_antitone y
  let t : Fin (n + 2) → ℝ := fun r ↦
    if r.val = 0 then 1 else if hr : r.val - 1 < n then y (σ ⟨r.val - 1, hr⟩) else 0
  let c : Fin (n + 1) → ℝ := fun k ↦ t k.castSucc - t k.succ
  let xk : Fin (n + 1) → (ι → Bool) := fun k i ↦ decide (i ∈ chainPrefix σ k)
  let vk : Fin (n + 1) → (ι → ℝ) := fun k i ↦ (xk k i).toReal
  have ht0 : t 0 = 1 := by simp [t]
  have htlast : t (Fin.last (n + 1)) = 0 := by
    dsimp only [t]; rw [ite_eq_right (by simp), dite_eq_right (by simp)]
  have hc_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))), 0 ≤ c k := fun k _ ↦ by
    dsimp only [c, t]
    by_cases hk0 : k.val = 0
    · rw [ite_eq_left (by simp [hk0]), ite_eq_right (by simp)]
      split_ifs with hr
      · exact sub_nonneg.mpr (hy _).2
      · norm_num
    · have hkc : k.castSucc.val - 1 < n := by simp; omega
      rw [ite_eq_right (by simp [hk0]), dite_eq_left hkc, ite_eq_right (by simp)]
      split_ifs with hks
      · exact sub_nonneg.mpr (hyσ (Fin.le_iff_val_le_val.mpr (by simp)))
      · exact sub_nonneg.mpr (hy _).1
  have hc_sum : ∑ k : Fin (n + 1), c k = 1 := by
    dsimp only [c]; rw [sum_sub_succ_fin t, ht0, htlast, sub_zero]
  have hvk_mem : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      vk k ∈ {z : ι → ℝ | ∀ i, z i ∈ Set.Icc 0 1} :=
    fun _ _ _ ↦ ⟨Bool.toReal_nonneg _, Bool.toReal_le_one _⟩
  have hcoord : ∀ e : ι, ∑ k : Fin (n + 1), c k * vk k e = y e := fun e ↦ by
    let i : Fin n := σ.symm e
    have hvk_eq : ∀ k : Fin (n + 1), vk k e = if i.val < k.val then (1 : ℝ) else 0 := fun k ↦ by
      dsimp only [vk, xk, i]
      by_cases hlt : (σ.symm e).val < k.val <;> simp [mem_chainPrefix_iff, hlt]
    simp_rw [hvk_eq]; dsimp only [c]
    rw [sum_sub_succ_mul_indicator_gt t i, htlast, sub_zero]; dsimp only [t]
    have hlt : i.succ.castSucc.val - 1 < n := by simp [i.isLt]
    rw [ite_eq_right (by simp), dite_eq_left hlt]
    have hfin : (⟨i.succ.castSucc.val - 1, hlt⟩ : Fin n) = i := by ext; simp
    rw [hfin, σ.apply_symm_apply]
  have hcomb : ∑ k : Fin (n + 1), c k • vk k = y :=
    funext fun e ↦ by simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; exact hcoord e
  have hlov : lovaszExtension g y = ∑ k : Fin (n + 1), c k • g (chainPrefix σ k) := by
    rw [lovaszExtension_eq_sum_greedyVec g hyσ]; simp_rw [← hcoord, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul, ← sum_greedyVec_chainPrefix_of_map_empty h0 σ k, mul_assoc,
      ← Finset.mul_sum]; congr 1
    rw [← Finset.sum_subset (Finset.subset_univ (chainPrefix σ k))]
    · exact Finset.sum_congr rfl fun e he ↦ by simp [vk, xk, mem_chainPrefix_iff.mp he]
    · exact fun e _ he ↦ by simp [vk, xk, mt mem_chainPrefix_iff.mpr he]
  calc
    lovaszExtension g y = ∑ k : Fin (n + 1), c k • g (chainPrefix σ k) := hlov
    _ ≤ ∑ k : Fin (n + 1), c k • ψ (vk k) := by
      refine Finset.sum_le_sum fun k hk ↦ smul_le_smul_of_nonneg_left ?_ (hc_nonneg k hk)
      have hsupp : BooleanFunction.boolSupport (xk k) = chainPrefix σ k :=
        boolSupport_decide_mem (chainPrefix σ k)
      rw [← hsupp]; exact hψ_ge (xk k)
    _ ≤ ψ (∑ k : Fin (n + 1), c k • vk k) := hψ_conc.le_map_sum hc_nonneg hc_sum hvk_mem
    _ = ψ y := by rw [hcomb]

end LovaszGeneral

section LovaszSupermodularOverestimator

private lemma unitExp_inj {ι : Type*} [DecidableEq ι] {i j : ι} :
    unitExp i = unitExp j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hj := congr_fun h j
  rw [unitExp_same, unitExp_def, decide_eq_true_iff] at hj; exact hj.symm

private lemma greedyVec_neg_left {ι K : Type*} [DecidableEq ι] [AddCommGroup K] {n : ℕ}
    (g : Finset ι → K) (π : Fin n ≃ ι) (i : ι) :
    greedyVec (fun S ↦ -g S) π i = -greedyVec g π i := by
  simpa only [zero_sub, greedyVec_const] using greedyVec_sub (fun _ : Finset ι ↦ (0 : K)) g π i

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Lovász greedy linear form $\ell_\pi(w) := \sum_{i \in \iota} w_i z_i^\pi$. -/
@[expose] noncomputable def lovaszGreedyForm {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι)
    (w : ι → ℝ) : ℝ :=
  ∑ i : ι, w i * greedyVec g π i

lemma lovaszGreedyForm_def {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι) (w : ι → ℝ) :
    lovaszGreedyForm g π w = ∑ i : ι, w i * greedyVec g π i := rfl

/-- Ordered-index formula $\ell_\pi(w) = \sum_{k=0}^{n-1} w_{\pi(k)} (g(P_{k+1}^\pi) - g(P_k^\pi))$
for `lovaszGreedyForm`. -/
theorem lovaszGreedyForm_eq_sum_fin {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι) (w : ι → ℝ) :
    lovaszGreedyForm g π w =
      ∑ k : Fin n, w (π k) * (g (chainPrefix π k.succ) - g (chainPrefix π k.castSucc)) := by
  rw [lovaszGreedyForm_def, ← Equiv.sum_comp π]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [greedyVec_sigma]

lemma lovaszGreedyForm_neg {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι) (w : ι → ℝ) :
    lovaszGreedyForm (fun S ↦ -g S) π w = -lovaszGreedyForm g π w := by
  simp only [lovaszGreedyForm_def, greedyVec_neg_left, mul_neg, Finset.sum_neg_distrib]

/-- Whenever $\pi$ orders $w$ nonincreasingly, `lovaszGreedyForm g π w` equals
`lovaszExtension g w`. -/
theorem lovaszGreedyForm_eq_lovaszExtension_of_antitone {n : ℕ} (g : Finset ι → ℝ) {w : ι → ℝ}
    {π : Fin n ≃ ι} (hwπ : Antitone (w ∘ π)) : lovaszGreedyForm g π w = lovaszExtension g w := by
  rw [lovaszGreedyForm_def, lovaszExtension_eq_sum_greedyVec g hwπ]

/-- The homogeneous linear pseudo-Boolean polynomial $L_\pi \in \mathcal{L}_\iota(\mathbb{R})$
placing `greedyVec g π j` at `unitExp j` and $0$ elsewhere. -/
@[expose] noncomputable def lovaszGreedyPoly {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι)
    (α : ι → Bool) : ℝ :=
  ∑ j : ι, if α = unitExp j then greedyVec g π j else 0

lemma lovaszGreedyPoly_def {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι) (α : ι → Bool) :
    lovaszGreedyPoly g π α = ∑ j : ι, if α = unitExp j then greedyVec g π j else 0 := rfl

@[simp, grind =] lemma lovaszGreedyPoly_unitExp {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι)
    (j : ι) : lovaszGreedyPoly g π (unitExp j) = greedyVec g π j := by
  rw [lovaszGreedyPoly_def]; simp only [unitExp_inj, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma lovaszGreedyPoly_of_monomialDeg_ne_one {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι)
    {α : ι → Bool} (hα : monomialDeg α ≠ 1) : lovaszGreedyPoly g π α = 0 :=
  lovaszGreedyPoly_def g π α ▸ Finset.sum_eq_zero fun j _ ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim (hα (h ▸ monomialDeg_unitExp j))

/-- `lovaszGreedyPoly g π` is a homogeneous linear pseudo-Boolean polynomial. -/
theorem isHomogLinearPoly_lovaszGreedyPoly {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι) :
    IsHomogLinearPoly (lovaszGreedyPoly g π) :=
  isHomogLinearPoly_iff.mpr fun _ hα ↦ lovaszGreedyPoly_of_monomialDeg_ne_one g π hα

/-- Continuous multilinear evaluation of `lovaszGreedyPoly g π` coincides with
`lovaszGreedyForm g π`. -/
@[simp, grind =] theorem evalReal_lovaszGreedyPoly {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι)
    (w : ι → ℝ) : evalReal (lovaszGreedyPoly g π) w = lovaszGreedyForm g π w := by
  rw [evalReal_eq_sum, lovaszGreedyForm_def]
  have hinner : ∀ α : ι → Bool,
      lovaszGreedyPoly g π α * (∏ i ∈ BooleanFunction.boolSupport α, w i) =
        ∑ j : ι, if α = unitExp j then greedyVec g π j *
          (∏ i ∈ BooleanFunction.boolSupport α, w i) else 0 := fun α ↦ by
    rw [lovaszGreedyPoly_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  simp_rw [hinner]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, boolSupport_unitExp,
    Finset.prod_singleton, mul_comm]

/-- Hypercube evaluation of `lovaszGreedyPoly g π` at $x$ equals
`lovaszGreedyForm g π (fun i ↦ (x i).toReal)`. -/
theorem evalCube_lovaszGreedyPoly {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι) (x : ι → Bool) :
    evalCube (lovaszGreedyPoly g π) x = lovaszGreedyForm g π (fun i ↦ (x i).toReal) := by
  rw [← evalReal_toReal, evalReal_lovaszGreedyPoly]

/-- Hypercube evaluation of `lovaszGreedyPoly g π` at $x$ sums `greedyVec g π` over
`BooleanFunction.boolSupport x`. -/
theorem evalCube_lovaszGreedyPoly_eq_sum_boolSupport {n : ℕ} (g : Finset ι → ℝ) (π : Fin n ≃ ι)
    (x : ι → Bool) :
    evalCube (lovaszGreedyPoly g π) x = ∑ i ∈ BooleanFunction.boolSupport x, greedyVec g π i := by
  rw [evalCube_lovaszGreedyPoly, lovaszGreedyForm_def, ← Finset.sum_subset (Finset.subset_univ _)]
  · exact Finset.sum_congr rfl fun i hi ↦ by
      rw [BooleanFunction.mem_boolSupport_iff.mp hi, Bool.toReal_true, one_mul]
  · intro i _ hi; cases hx : x i
    · rw [Bool.toReal_false, zero_mul]
    · exact False.elim (hi (BooleanFunction.mem_boolSupport_iff.mpr hx))

/-- **Lovász Supermodularity–Concavity Theorem**: for normalized supermodular $g : \mathrm{Finset}\,
\iota \to \mathbb{R}$, `lovaszExtension g` is concave on $\mathbb{R}^\iota$. -/
theorem IsSupermodular.concaveOn_lovaszExtension {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (hg : IsSupermodular g) : ConcaveOn ℝ Set.univ (lovaszExtension g) := by
  have hconc : ConcaveOn ℝ Set.univ (fun w ↦ -lovaszExtension (-g) w) :=
    ((isSubmodular_neg_iff.mpr hg).convexOn_lovaszExtension (by simp [h0])).neg
  have heq : (fun w ↦ -lovaszExtension (-g) w) = lovaszExtension g := funext fun w ↦ by
    change -lovaszExtension (fun S ↦ -g S) w = _; rw [lovaszExtension_neg, neg_neg]
  rwa [heq] at hconc

/-- For $g : \mathrm{Finset}\,\iota \to \mathbb{R}$ with $g(\emptyset) = 0$, $g$ is supermodular if
and only if `lovaszExtension g` is concave on $\mathbb{R}^\iota$. -/
theorem isSupermodular_iff_concaveOn_lovaszExtension {g : Finset ι → ℝ} (h0 : g ∅ = 0) :
    IsSupermodular g ↔ ConcaveOn ℝ Set.univ (lovaszExtension g) := by
  refine ⟨fun hg ↦ hg.concaveOn_lovaszExtension h0, fun hconc ↦ ?_⟩
  rw [← isSubmodular_neg_iff, isSubmodular_iff_convexOn_lovaszExtension (by simp [h0])]
  exact (funext fun w ↦ lovaszExtension_neg g w) ▸ hconc.neg

/-- **Superadditivity of the Lovász Extension**: for normalized supermodular $g$,
$\hat{g}(u) + \hat{g}(v) \le \hat{g}(u + v)$ for all $u, v \in \mathbb{R}^\iota$. -/
theorem IsSupermodular.lovaszExtension_add_le {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (hg : IsSupermodular g) (u v : ι → ℝ) :
    lovaszExtension g u + lovaszExtension g v ≤ lovaszExtension g (u + v) := by
  have hsub := (isSubmodular_iff_lovaszExtension_subadditive (f := -g) (by simp [h0])).mp
    (isSubmodular_neg_iff.mpr hg) u v
  change lovaszExtension (fun S ↦ -g S) (u + v) ≤
    lovaszExtension (fun S ↦ -g S) u + lovaszExtension (fun S ↦ -g S) v at hsub
  rw [lovaszExtension_neg, lovaszExtension_neg, lovaszExtension_neg] at hsub; linarith

/-- Every greedy linear form `lovaszGreedyForm g π` overestimates `lovaszExtension g` on
$\mathbb{R}^\iota$ when $g$ is normalized and supermodular. -/
theorem IsSupermodular.lovaszExtension_le_lovaszGreedyForm {n : ℕ} {g : Finset ι → ℝ}
    (h0 : g ∅ = 0) (hg : IsSupermodular g) (π : Fin n ≃ ι) (w : ι → ℝ) :
    lovaszExtension g w ≤ lovaszGreedyForm g π w := by
  have hB : greedyVec (-g) π ∈ basePolyhedron (-g) :=
    greedyVec_mem_basePolyhedron (by simp [h0]) (isSubmodular_neg_iff.mpr hg) π
  have hle := sum_mul_le_lovaszExtension_of_mem_basePolyhedron (by simp [h0]) w hB
  change lovaszGreedyForm (fun S ↦ -g S) π w ≤ lovaszExtension (fun S ↦ -g S) w at hle
  rwa [lovaszGreedyForm_neg, lovaszExtension_neg, neg_le_neg_iff] at hle

/-- **Pointwise Minimum of Greedy Linear Overestimators**: for normalized supermodular $g$ and any
$w \in \mathbb{R}^\iota$, `lovaszExtension g w` is the least value of `lovaszGreedyForm g π w`
over all bijections $\pi : \mathrm{Fin}\,|\iota| \simeq \iota$. -/
theorem IsSupermodular.isLeast_lovaszGreedyForm {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (hg : IsSupermodular g) (w : ι → ℝ) :
    IsLeast (Set.range (fun π : Fin (Fintype.card ι) ≃ ι ↦ lovaszGreedyForm g π w))
      (lovaszExtension g w) := by
  obtain ⟨σ, hwσ⟩ := exists_equiv_antitone w
  refine ⟨⟨σ, lovaszGreedyForm_eq_lovaszExtension_of_antitone g hwσ⟩, ?_⟩
  rintro _ ⟨π, rfl⟩; exact hg.lovaszExtension_le_lovaszGreedyForm h0 π w

/-- For normalized supermodular $g$, every `lovaszGreedyPoly g π` overestimates $g(S(x))$ on
$\{0, 1\}^\iota$. -/
theorem IsSupermodular.le_evalCube_lovaszGreedyPoly {n : ℕ} {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    (hg : IsSupermodular g) (π : Fin n ≃ ι) (x : ι → Bool) :
    g (BooleanFunction.boolSupport x) ≤ evalCube (lovaszGreedyPoly g π) x := by
  rw [← lovaszExtension_toReal_eq_boolSupport h0 x, evalCube_lovaszGreedyPoly]
  exact hg.lovaszExtension_le_lovaszGreedyForm h0 π _

/-- For normalized supermodular $g$, `lovaszGreedyPoly g π - mobiusCoeff (ofSetFn g)` belongs to
`binaryNonnegCone ι`. -/
theorem IsSupermodular.lovaszGreedyPoly_sub_mobiusCoeff_mem_binaryNonnegCone {n : ℕ}
    {g : Finset ι → ℝ} (h0 : g ∅ = 0) (hg : IsSupermodular g) (π : Fin n ≃ ι) :
    lovaszGreedyPoly g π - mobiusCoeff (ofSetFn g) ∈ binaryNonnegCone ι := by
  rw [mem_binaryNonnegCone_iff, isBinaryNonneg_iff]; intro x
  rw [evalCube_sub, evalCube_mobiusCoeff, ofSetFn_apply, sub_nonneg]
  exact hg.le_evalCube_lovaszGreedyPoly h0 π x

/-- Exact binary attainment: when `(fun i ↦ (x i).toReal) ∘ π` is antitone and $g(\emptyset) = 0$,
`evalCube (lovaszGreedyPoly g π) x` equals $g(S(x))$. -/
theorem evalCube_lovaszGreedyPoly_eq_of_antitone {n : ℕ} {g : Finset ι → ℝ} (h0 : g ∅ = 0)
    {x : ι → Bool} {π : Fin n ≃ ι} (hxπ : Antitone ((fun i ↦ (x i).toReal) ∘ π)) :
    evalCube (lovaszGreedyPoly g π) x = g (BooleanFunction.boolSupport x) := by
  rw [evalCube_lovaszGreedyPoly, lovaszGreedyForm_eq_lovaszExtension_of_antitone g hxπ,
    lovaszExtension_toReal_eq_boolSupport h0]

/-- **Continuous Unit-Box Sandwich**: for normalized supermodular $g$, any $\pi$, and any
$y \in [0, 1]^\iota$, $\mu(g \circ S)(y) \le \hat{g}(y) \le \ell_\pi(y)$. -/
theorem IsSupermodular.evalReal_mobiusCoeff_ofSetFn_le_lovaszExtension_and_le {n : ℕ}
    {g : Finset ι → ℝ} (h0 : g ∅ = 0) (hg : IsSupermodular g) (π : Fin n ≃ ι)
    {y : ι → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    evalReal (mobiusCoeff (ofSetFn g)) y ≤ lovaszExtension g y ∧
      lovaszExtension g y ≤ evalReal (lovaszGreedyPoly g π) y := by
  refine ⟨?_, evalReal_lovaszGreedyPoly g π y ▸ hg.lovaszExtension_le_lovaszGreedyForm h0 π y⟩
  obtain ⟨σ, hyσ⟩ := exists_equiv_antitone y
  have hbn := hg.lovaszGreedyPoly_sub_mobiusCoeff_mem_binaryNonnegCone h0 σ
  have hnonneg := (isBinaryNonneg_iff_forall_mem_Icc.mp (mem_binaryNonnegCone_iff.mp hbn)) y hy
  rwa [evalReal_sub, evalReal_lovaszGreedyPoly,
    lovaszGreedyForm_eq_lovaszExtension_of_antitone g hyσ, sub_nonneg] at hnonneg

end LovaszSupermodularOverestimator

/-! ### Submodular NNS Reduction of Binary Non-Negativity and BPO -/

section SubmodularNNSReduction

private lemma signedSupport_decomp {ι : Type*} [Fintype ι] (f : (ι → Bool) → ℝ) :
    let f₁ : (ι → Bool) → ℝ := fun α ↦ if monomialDeg α ≤ 1 then f α else min (f α) 0
    let f₂ : (ι → Bool) → ℝ := fun α ↦ if monomialDeg α ≤ 1 then 0 else max (f α) 0
    f = f₁ + f₂ ∧ IsNNS f₁ ∧ IsNPS f₂ ∧ evalCube f₂ (fun _ ↦ false) = 0 := by
  refine ⟨funext fun α ↦ ?_, fun α hα ↦ ?_, fun α hα ↦ ?_, ?_⟩
  · dsimp only [Pi.add_apply]; by_cases h : monomialDeg α ≤ 1 <;> simp [h, min_add_max]
  · simp only [show ¬ (monomialDeg α ≤ 1) by omega, ↓reduceIte]; exact min_le_right _ _
  · simp only [show ¬ (monomialDeg α ≤ 1) by omega, ↓reduceIte]; exact le_max_right _ _
  · rw [evalCube_const_false]; simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Adding any `lovaszGreedyPoly` to an `IsNNS` polynomial preserves `IsNNS`. -/
theorem isNNS_add_lovaszGreedyPoly_of_isNNS {n : ℕ} {f₁ : (ι → Bool) → ℝ} (hf₁ : IsNNS f₁)
    (g : Finset ι → ℝ) (π : Fin n ≃ ι) : IsNNS (f₁ + lovaszGreedyPoly g π) :=
  hf₁.add (isHomogLinearPoly_lovaszGreedyPoly g π).isAffinePoly.isNNS

/-- Adding any `lovaszGreedyPoly` to an `IsNNS` polynomial produces a submodular polynomial on
$\{0, 1\}^\iota$. -/
theorem isSubmodular_evalCube_add_lovaszGreedyPoly {n : ℕ} {f₁ : (ι → Bool) → ℝ} (hf₁ : IsNNS f₁)
    (g : Finset ι → ℝ) (π : Fin n ≃ ι) :
    TauCeti.IsSubmodular (evalCube (f₁ + lovaszGreedyPoly g π)) :=
  (isNNS_add_lovaszGreedyPoly_of_isNNS hf₁ g π).isSubmodular_evalCube

/-- For any decomposition $f = f_1 + f_2$ with `IsNPS f₂` and $f_2(0) = 0$, every permutation
overestimator satisfies $(f_1 + L_\pi(f_2)) - f \in \mathsf{BN}_\iota$. -/
theorem add_lovaszGreedyPoly_sub_mem_binaryNonnegCone {n : ℕ} {f f₁ f₂ : (ι → Bool) → ℝ}
    (hf_eq : f = f₁ + f₂) (hf₂ : IsNPS f₂) (hf₂0 : evalCube f₂ (fun _ ↦ false) = 0)
    (π : Fin n ≃ ι) :
    (f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π) - f ∈ binaryNonnegCone ι := by
  have hg0 : toSetFn (evalCube f₂) ∅ = 0 := by rw [toSetFn_apply]; convert hf₂0; simp
  have hgsup : IsSupermodular (toSetFn (evalCube f₂)) :=
    isSupermodular_toSetFn_iff.mpr hf₂.isSupermodular_evalCube
  rw [mem_binaryNonnegCone_iff, isBinaryNonneg_iff]; intro x
  have hle := hgsup.le_evalCube_lovaszGreedyPoly hg0 π x
  have hgx : toSetFn (evalCube f₂) (BooleanFunction.boolSupport x) = evalCube f₂ x := by
    change ofSetFn (toSetFn (evalCube f₂)) x = evalCube f₂ x; rw [ofSetFn_toSetFn]
  rw [hgx] at hle; rw [hf_eq, evalCube_sub, evalCube_add, evalCube_add]; linarith

/-- For any decomposition $f = f_1 + f_2$ with `IsNPS f₂` and $f_2(0) = 0$, $f(x)$ is the least
value of $(f_1 + L_\pi(f_2))(x)$ over all bijections $\pi : \mathrm{Fin}\,|\iota| \simeq \iota$. -/
theorem isLeast_evalCube_add_lovaszGreedyPoly {f f₁ f₂ : (ι → Bool) → ℝ}
    (hf_eq : f = f₁ + f₂) (hf₂ : IsNPS f₂) (hf₂0 : evalCube f₂ (fun _ ↦ false) = 0)
    (x : ι → Bool) :
    IsLeast
      (Set.range (fun π : Fin (Fintype.card ι) ≃ ι ↦
        evalCube (f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π) x))
      (evalCube f x) := by
  have hg0 : toSetFn (evalCube f₂) ∅ = 0 := by rw [toSetFn_apply]; convert hf₂0; simp
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone (fun i : ι ↦ (x i).toReal)
  refine ⟨⟨σ, ?_⟩, ?_⟩
  · dsimp only
    have hgx : toSetFn (evalCube f₂) (BooleanFunction.boolSupport x) = evalCube f₂ x := by
      change ofSetFn (toSetFn (evalCube f₂)) x = evalCube f₂ x; rw [ofSetFn_toSetFn]
    rw [hf_eq, evalCube_add, evalCube_add, evalCube_lovaszGreedyPoly_eq_of_antitone hg0 hxσ, hgx]
  · rintro _ ⟨π, rfl⟩
    have hx_ge := (mem_binaryNonnegCone_iff.mp
      (add_lovaszGreedyPoly_sub_mem_binaryNonnegCone hf_eq hf₂ hf₂0 π)) x
    rwa [evalCube_sub, sub_nonneg] at hx_ge

/-- **Submodular NNS Reduction of Binary Non-Negativity**: for $f = f_1 + f_2$ with `IsNNS f₁`,
`IsNPS f₂`, and $f_2(0) = 0$, $f \in \mathsf{BN}_\iota$ iff every $f_1 + L_\pi(f_2)$ lies in
$\mathsf{BN}_\iota \cap \mathsf{NNS}_\iota(\mathbb{R})$. -/
theorem mem_binaryNonnegCone_iff_forall_add_lovaszGreedyPoly {f f₁ f₂ : (ι → Bool) → ℝ}
    (hf_eq : f = f₁ + f₂) (hf₁ : IsNNS f₁) (hf₂ : IsNPS f₂)
    (hf₂0 : evalCube f₂ (fun _ ↦ false) = 0) :
    f ∈ binaryNonnegCone ι ↔
      ∀ π : Fin (Fintype.card ι) ≃ ι,
        f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π ∈ binaryNonnegCone ι ∧
          IsNNS (f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π) := by
  refine ⟨fun hf π ↦ ⟨?_, isNNS_add_lovaszGreedyPoly_of_isNNS hf₁ _ π⟩, fun hall ↦ ?_⟩
  · rw [mem_binaryNonnegCone_iff, isBinaryNonneg_iff] at hf ⊢
    exact fun x ↦ (hf x).trans ((isLeast_evalCube_add_lovaszGreedyPoly hf_eq hf₂ hf₂0 x).2 ⟨π, rfl⟩)
  · rw [mem_binaryNonnegCone_iff, isBinaryNonneg_iff]; intro x
    obtain ⟨π, hπ⟩ := (isLeast_evalCube_add_lovaszGreedyPoly hf_eq hf₂ hf₂0 x).1
    exact hπ ▸ (mem_binaryNonnegCone_iff.mp (hall π).1) x

/-- Simplified equivalence form of `mem_binaryNonnegCone_iff_forall_add_lovaszGreedyPoly` testing
`f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π ∈ binaryNonnegCone ι` across all $\pi$. -/
theorem mem_binaryNonnegCone_iff_forall_add_lovaszGreedyPoly' {f f₁ f₂ : (ι → Bool) → ℝ}
    (hf_eq : f = f₁ + f₂) (hf₁ : IsNNS f₁) (hf₂ : IsNPS f₂)
    (hf₂0 : evalCube f₂ (fun _ ↦ false) = 0) :
    f ∈ binaryNonnegCone ι ↔
      ∀ π : Fin (Fintype.card ι) ≃ ι,
        f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π ∈ binaryNonnegCone ι := by
  rw [mem_binaryNonnegCone_iff_forall_add_lovaszGreedyPoly hf_eq hf₁ hf₂ hf₂0]
  exact forall_congr' fun π ↦
    and_iff_left (isNNS_add_lovaszGreedyPoly_of_isNNS hf₁ (toSetFn (evalCube f₂)) π)

/-- **Submodular NNS Reduction of Conic BPO Duality**: for $f = f_1 + f_2$ with `IsNNS f₁`,
`IsNPS f₂`, and $f_2(0) = 0$, `bpoMinVal f` is the greatest $c \in \mathbb{R}$ such that
$f_1 + L_\pi(f_2) - c \in \mathsf{BN}_\iota$ for all $\pi$. -/
theorem isGreatest_bpoDual_add_lovaszGreedyPoly {f f₁ f₂ : (ι → Bool) → ℝ}
    (hf_eq : f = f₁ + f₂) (hf₁ : IsNNS f₁) (hf₂ : IsNPS f₂)
    (hf₂0 : evalCube f₂ (fun _ ↦ false) = 0) :
    IsGreatest
      {c : ℝ | ∀ π : Fin (Fintype.card ι) ≃ ι,
        f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π - constPoly c ∈ binaryNonnegCone ι}
      (bpoMinVal f) := by
  have hset :
      {c : ℝ | ∀ π : Fin (Fintype.card ι) ≃ ι,
        f₁ + lovaszGreedyPoly (toSetFn (evalCube f₂)) π - constPoly c ∈ binaryNonnegCone ι} =
      {c : ℝ | f - constPoly c ∈ binaryNonnegCone ι} := by
    ext c
    have hfc_eq : f - constPoly c = (f₁ - constPoly c) + f₂ := by rw [hf_eq]; abel
    have hf₁c : IsNNS (f₁ - constPoly c) := by
      have hsub : f₁ - constPoly c = f₁ + constPoly (-c) := by rw [constPoly_neg, sub_eq_add_neg]
      exact hsub ▸ hf₁.add (isAffinePoly_constPoly (-c)).isNNS
    change (∀ π : Fin (Fintype.card ι) ≃ ι, _) ↔ f - constPoly c ∈ binaryNonnegCone ι
    rw [mem_binaryNonnegCone_iff_forall_add_lovaszGreedyPoly' hfc_eq hf₁c hf₂ hf₂0]
    exact forall_congr' fun π ↦ by rw [sub_add_eq_add_sub]
  exact hset ▸ isGreatest_bpoDual f

/-- Explicit signed-support instantiation of the submodular NNS characterization of
`f ∈ binaryNonnegCone ι`. -/
theorem mem_binaryNonnegCone_iff_forall_signedSupport_lovaszGreedyPoly (f : (ι → Bool) → ℝ) :
    f ∈ binaryNonnegCone ι ↔
      ∀ π : Fin (Fintype.card ι) ≃ ι,
        (fun α ↦ if monomialDeg α ≤ 1 then f α else min (f α) 0) +
          lovaszGreedyPoly
            (toSetFn (evalCube (fun α ↦ if monomialDeg α ≤ 1 then 0 else max (f α) 0))) π ∈
          binaryNonnegCone ι := by
  obtain ⟨heq, hf₁, hf₂, hf₂0⟩ := signedSupport_decomp f
  exact mem_binaryNonnegCone_iff_forall_add_lovaszGreedyPoly' heq hf₁ hf₂ hf₂0

/-- Explicit signed-support instantiation of the submodular NNS conic BPO duality formula for
`bpoMinVal f`. -/
theorem isGreatest_bpoDual_signedSupport_lovaszGreedyPoly (f : (ι → Bool) → ℝ) :
    IsGreatest
      {c : ℝ | ∀ π : Fin (Fintype.card ι) ≃ ι,
        (fun α ↦ if monomialDeg α ≤ 1 then f α else min (f α) 0) +
          lovaszGreedyPoly
            (toSetFn (evalCube (fun α ↦ if monomialDeg α ≤ 1 then 0 else max (f α) 0))) π -
          constPoly c ∈ binaryNonnegCone ι}
      (bpoMinVal f) := by
  obtain ⟨heq, hf₁, hf₂, hf₂0⟩ := signedSupport_decomp f
  exact isGreatest_bpoDual_add_lovaszGreedyPoly heq hf₁ hf₂ hf₂0

end SubmodularNNSReduction

end PaperLib.Optimization.PseudoBoolean
