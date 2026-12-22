module

public import PaperLib.Dynamics.IteratedFunctionSystem.CodeSpace
public import PaperLib.Dynamics.IteratedFunctionSystem.Hutchinson
public import PaperLib.Topology.FixedPoint.MultiStepHutchinson

/-!
# Generalized Iterated Function Systems and Code-Space Attractor Approximation

Generalizing Hutchinson's iterated function systems from unary maps $X \to X$ to $m$-ary
contractions $(\mathrm{Fin}\,m \to X) \to X$ under the supremum pseudometric and Matkowski–Rus
comparison functions yields generalized iterated function systems (GIFS) of order $m$
(Mihail–Miculescu, Strobin–Swaczyna). Working directly on canonical $m$-ary map families
`f : ι → (Fin m → X) → X` over `PaperLib.Topology.FixedPoint.MultiStepHutchinson`, this module
develops composed tree evaluations, grafting and leaf expansions, uniform comparison extraction, the
unary ($m = 1$) bridge, binary ($m = 2$) nonlinear/affine/projection witnesses on $\mathbb{R}$,
iterated comparison bounds, unary attractor agreement, branch diagonal fixed points, and code-space
cylinder self-similarity, uniform diameter decay, and Hausdorff approximation.

## Main declarations
- `Dynamics.evalCode`, `Dynamics.evalCodeIterated`, `Dynamics.evalCode_graft`,
  `Dynamics.evalCode_eq_truncate_subtree`, `Dynamics.evalCode_snoc`, `Dynamics.evalUnaryWord`,
  `Dynamics.evalCode_unary_eq`, `Dynamics.cubeSet`, `Dynamics.codeImage`, `Dynamics.diagUnionMap`,
  `Dynamics.iterate_diagUnionMap_eq_iUnion_codeImage`,
  `Dynamics.eq_iUnion_codeImage_of_diagUnionMap_eq`: composed tree maps, grafting and leaf
  expansions, unary specialization, cubes, cylinder images, and diagonal union expansions.
- `Dynamics.IsUniformMultiPhiContraction`, `Dynamics.isUniformMultiPhiContraction_supComparison`,
  `Dynamics.forall_isGenMatkowskiContraction_iff_exists_isUniformMultiPhiContraction`,
  `Dynamics.IsHyperbolicGIFSWith`, `Dynamics.IsHyperbolicGIFS`, `Dynamics.liftUnaryIFS`,
  `Dynamics.projUnaryIFS`, `Dynamics.equivUnaryIFS`, `Dynamics.nonlinearBinaryGIFS`,
  `Dynamics.halfBinaryGIFS`, `Dynamics.projBinaryGIFS`: GIFS contraction hierarchy, uniform
  comparison extraction, unary ($m = 1$) bridge, and binary ($m = 2$) witnesses on $\mathbb{R}$.
- `Dynamics.dist_evalCode_le`, `Dynamics.diam_codeImage_le`, `Dynamics.hausdorffDist_codeImage_le`,
  `Dynamics.hausdorffDist_iUnion_codeImage_le`, `Dynamics.tendsto_diam_codeImage_zero`,
  `Dynamics.tendsto_hausdorffDist_iUnion_codeImage_zero_of_fixed`,
  `Dynamics.dist_presicSeq_multiStepAttractor_le_iterate`,
  `Dynamics.multiStepAttractor_liftUnaryIFS_eq_attractor`, `Dynamics.branchFixedPoint`,
  `Dynamics.mem_multiStepAttractor_of_presicDiag_eq`,
  `Dynamics.branchFixedPoint_mem_multiStepAttractor`, `Dynamics.continuous_evalCode`,
  `Dynamics.isCompact_codeImage`, `Dynamics.multiStepAttractor_eq_iUnion_codeImage`,
  `Dynamics.tendsto_sup_diam_codeImage_zero`,
  `Dynamics.tendsto_hausdorffDist_multiStepAttractor_iUnion_codeImage`,
  `Dynamics.codeUnionCompacts`, `Dynamics.tendsto_codeUnionCompacts`: iterated comparison bounds,
  block convergence rate, unary attractor agreement, branch fixed points, cylinder self-similarity,
  diameter decay, and Hausdorff code approximation.

## Source correspondence
- `sec:generalized-attractor`: module overview.
- `def:eval-code`: `Dynamics.evalCode`, `Dynamics.evalCodeIterated`, `Dynamics.cubeSet`,
  `Dynamics.codeImage`, `Dynamics.diagUnionMap`, `Dynamics.diagUnionMap_eq_multiStepHutchinsonOp`.
- `thm:eval-code-grafting`: `Dynamics.evalCode_graft`, `Dynamics.evalCode_eq_truncate_subtree`,
  `Dynamics.evalCode_snoc`.
- `prop:unary-code-specialization`: `Dynamics.evalUnaryWord`, `Dynamics.evalCode_unary_eq`.
- `thm:diag-union-iterate`: `Dynamics.iterate_diagUnionMap_eq_iUnion_codeImage`,
  `Dynamics.eq_iUnion_codeImage_of_diagUnionMap_eq`.
- `def:gifs-contractions`: `Dynamics.IsUniformMultiPhiContraction`,
  `Dynamics.IsUniformMultiPhiContraction.isMultiStepPhiContraction`,
  `Dynamics.IsUniformMultiPhiContraction.lipschitzWith_one`,
  `Dynamics.IsUniformMultiPhiContraction.continuous`, `Dynamics.IsHyperbolicGIFSWith`,
  `Dynamics.IsHyperbolicGIFS`.
- `prop:gifs-uniform-comparison-and-unary`: `Dynamics.isUniformMultiPhiContraction_supComparison`,
  `Dynamics.forall_isGenMatkowskiContraction_iff_exists_isUniformMultiPhiContraction`,
  `Dynamics.IsHyperbolicGIFSWith.isUniformMultiPhiContraction`,
  `Dynamics.IsHyperbolicGIFSWith.isGenMatkowskiContraction`, `Dynamics.liftUnaryIFS`,
  `Dynamics.projUnaryIFS`, `Dynamics.equivUnaryIFS`,
  `Dynamics.isHyperbolicGIFSWith_liftUnaryIFS_iff`, `Dynamics.isHyperbolicIFSWith_projUnaryIFS_iff`,
  `Dynamics.isGenMatkowskiContraction_liftUnaryIFS_iff`,
  `Dynamics.forall_isGenMatkowskiContraction_one_iff`,
  `Dynamics.isUniformMultiPhiContraction_liftUnaryIFS_iff`,
  `Dynamics.isUniformMultiPhiContraction_one_iff`.
- `ex:gifs-binary-witnesses`: `Dynamics.nonlinearBinaryGIFS`,
  `Dynamics.nonlinearBinaryGIFS_zero_ne_one`,
  `Dynamics.isUniformMultiPhiContraction_nonlinearBinaryGIFS`,
  `Dynamics.not_isHyperbolicGIFSWith_nonlinearBinaryGIFS`,
  `Dynamics.not_isHyperbolicGIFS_nonlinearBinaryGIFS`, `Dynamics.halfBinaryGIFS`,
  `Dynamics.isHyperbolicGIFSWith_halfBinaryGIFS`, `Dynamics.projBinaryGIFS`,
  `Dynamics.not_forall_isGenMatkowskiContraction_projBinaryGIFS`.
- `thm:code-comparison-contraction`: `Dynamics.dist_evalCode_le`, `Dynamics.diam_codeImage_le`,
  `Dynamics.hausdorffDist_codeImage_le`, `Dynamics.hausdorffDist_iUnion_codeImage_le`,
  `Dynamics.tendsto_diam_codeImage_zero`,
  `Dynamics.tendsto_hausdorffDist_iUnion_codeImage_zero_of_fixed`.
- `thm:gifs-attractor`: `Dynamics.coe_presicDiag_multiStepHutchinsonOp`,
  `Dynamics.diagUnionMap_multiStepAttractor`, `Dynamics.eq_multiStepAttractor_of_diagUnionMap_eq`,
  `Dynamics.dist_presicSeq_multiStepAttractor_le_iterate`,
  `Dynamics.multiStepAttractor_liftUnaryIFS_eq_attractor`.
- `prop:gifs-branch-fixed-points`: `Dynamics.existsUnique_presicDiag_eq`,
  `Dynamics.branchFixedPoint`, `Dynamics.presicDiag_branchFixedPoint`,
  `Dynamics.eq_branchFixedPoint_of_presicDiag_eq`,
  `Dynamics.mem_multiStepAttractor_of_presicDiag_eq`,
  `Dynamics.branchFixedPoint_mem_multiStepAttractor`.
- `thm:gifs-code-approximation`: `Dynamics.continuous_evalCode`,
  `Dynamics.continuous_evalCodeIterated`, `Dynamics.isCompact_codeImage`,
  `Dynamics.multiStepAttractor_eq_iUnion_codeImage`, `Dynamics.sup_diam_codeImage_le`,
  `Dynamics.tendsto_sup_diam_codeImage_zero`,
  `Dynamics.hausdorffDist_multiStepAttractor_iUnion_codeImage_le_of_lt`,
  `Dynamics.hausdorffDist_multiStepAttractor_iUnion_codeImage_le_of_isCompact`,
  `Dynamics.hausdorffDist_multiStepAttractor_iUnion_codeImage_le_pow`,
  `Dynamics.tendsto_hausdorffDist_multiStepAttractor_iUnion_codeImage`,
  `Dynamics.codeUnionCompacts`, `Dynamics.codeUnionCompacts_eq_iterate_presicDiag`,
  `Dynamics.tendsto_codeUnionCompacts`.
-/

@[expose] public section

namespace Dynamics

section ComposedTreeMaps

open Set

variable {ι X : Type*} {m : ℕ}

/-- Recursive composed tree map $f_\alpha : ((\mathrm{Fin}\,k \to \mathrm{Fin}\,m) \to X) \to X$
for $\alpha \in {}_k\Omega(\iota, m)$ and $f : \iota \to (\mathrm{Fin}\,m \to X) \to X$. -/
def evalCode (f : ι → (Fin m → X) → X) :
    ∀ {k : ℕ}, CodePrefix ι m k → ((Fin k → Fin m) → X) → X
  | 0, _, x => x Fin.elim0
  | _ + 1, α, x => f α.rootSymbol (fun i ↦ evalCode f (α.child i) (fun ε ↦ x (Fin.cons i ε)))

lemma evalCode_zero_def (f : ι → (Fin m → X) → X) (α : CodePrefix ι m 0) :
    evalCode f α = fun x : (Fin 0 → Fin m) → X ↦ x Fin.elim0 := rfl

@[simp, grind =] lemma evalCode_zero (f : ι → (Fin m → X) → X) (α : CodePrefix ι m 0)
    (x : (Fin 0 → Fin m) → X) : evalCode f α x = x Fin.elim0 := rfl

lemma evalCode_succ_def (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m (k + 1)) :
    evalCode f α = fun x : (Fin (k + 1) → Fin m) → X ↦
      f α.rootSymbol (fun i ↦ evalCode f (α.child i) (fun ε ↦ x (Fin.cons i ε))) := rfl

@[simp, grind =] lemma evalCode_succ (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m (k + 1))
    (x : (Fin (k + 1) → Fin m) → X) :
    evalCode f α x =
      f α.rootSymbol (fun i ↦ evalCode f (α.child i) (fun ε ↦ x (Fin.cons i ε))) := rfl

private lemma evalCode_reindex (f : ι → (Fin m → X) → X) {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    (α : CodePrefix ι m k₁) (x : (Fin k₂ → Fin m) → X) :
    evalCode f (α.reindex hk) x = evalCode f α (fun ε ↦ x (ε ∘ Fin.cast hk.symm)) := by
  subst hk; rfl

/-- Composed tree map $\tilde{f}_\alpha : X_k \to X$ on `Dynamics.IteratedProduct m X k`. -/
def evalCodeIterated (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k)
    (x : IteratedProduct m X k) : X := evalCode f α (IteratedProduct.equivFun m X k x)

lemma evalCodeIterated_def (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k)
    (x : IteratedProduct m X k) :
    evalCodeIterated f α x = evalCode f α (IteratedProduct.equivFun m X k x) := rfl

@[simp, grind =] lemma evalCodeIterated_zero (f : ι → (Fin m → X) → X) (α : CodePrefix ι m 0)
    (x : IteratedProduct m X 0) : evalCodeIterated f α x = x := rfl

@[simp, grind =] lemma evalCodeIterated_succ (f : ι → (Fin m → X) → X) {k : ℕ}
    (α : CodePrefix ι m (k + 1)) (x : IteratedProduct m X (k + 1)) :
    evalCodeIterated f α x =
      f α.rootSymbol (fun i ↦ evalCodeIterated f (α.child i) (x i)) := by
  simp only [evalCodeIterated_def, evalCode_succ]
  refine congr_arg (f α.rootSymbol) (funext fun i ↦ congr_arg (evalCode f (α.child i)) ?_)
  ext ε; exact IteratedProduct.equivFun_succ_cons m k x i ε

/-- General $p + q$ subtree grafting identity for `Dynamics.evalCode`: evaluating `α.graft β` at `x`
equals evaluating `α` at `ε ↦ evalCode f (β ε) (δ ↦ x (Fin.append ε δ))`. -/
theorem evalCode_graft (f : ι → (Fin m → X) → X) :
    ∀ {p q : ℕ} (α : CodePrefix ι m p) (β : (Fin p → Fin m) → CodePrefix ι m q)
      (x : (Fin (p + q) → Fin m) → X),
      evalCode f (α.graft β) x =
        evalCode f α (fun ε ↦ evalCode f (β ε) (fun δ ↦ x (Fin.append ε δ)))
  | 0, q, α, β, x => by
    have h0 : 0 + q = q := Nat.zero_add q
    have hx : x = fun ε ↦ (fun δ : Fin q → Fin m ↦ x (δ ∘ Fin.cast h0)) (ε ∘ Fin.cast h0.symm) :=
      rfl
    conv_lhs => rw [hx, ← evalCode_reindex f h0 (α.graft β) (fun δ ↦ x (δ ∘ Fin.cast h0))]
    rw [evalCode_zero, CodePrefix.graft_zero_reindex]
    refine congr_arg (evalCode f (β Fin.elim0)) (funext fun δ ↦ congr_arg x (funext fun j ↦ ?_))
    have hj : j = Fin.natAdd 0 (Fin.cast h0 j) := Fin.ext (Nat.zero_add (j : ℕ)).symm
    conv_rhs => rw [hj, Fin.append_right]
    rfl
  | p + 1, q, α, β, x => by
    have h1 : p + 1 + q = (p + q) + 1 := Nat.succ_add p q
    have hx : x = fun ε ↦
        (fun δ : Fin ((p + q) + 1) → Fin m ↦ x (δ ∘ Fin.cast h1)) (ε ∘ Fin.cast h1.symm) := rfl
    conv_lhs => rw [hx, ← evalCode_reindex f h1 (α.graft β) (fun δ ↦ x (δ ∘ Fin.cast h1))]
    rw [evalCode_succ, evalCode_succ, CodePrefix.rootSymbol_graft_reindex]
    refine congr_arg (f α.rootSymbol) (funext fun i ↦ ?_)
    rw [CodePrefix.child_graft_reindex, evalCode_graft f (α.child i)]
    refine congr_arg (evalCode f (α.child i)) (funext fun ε ↦
      congr_arg (evalCode f (β (Fin.cons i ε))) (funext fun δ ↦ congr_arg x (funext fun j ↦ ?_)))
    simp only [Function.comp_apply]
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) j
    · refine Fin.cases rfl (fun j ↦ ?_) j
      have hcast : Fin.cast h1 (Fin.castAdd q j.succ) = (Fin.castAdd q j).succ := rfl
      rw [hcast, Fin.cons_succ, Fin.append_left, Fin.append_left, Fin.cons_succ]
    · have hcast : Fin.cast h1 (Fin.natAdd (p + 1) j) = (Fin.natAdd p j).succ := by
        ext; simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]; omega
      rw [hcast, Fin.cons_succ, Fin.append_right, Fin.append_right]

/-- Decomposition of `Dynamics.evalCode` into `α.truncate` and depth-$q$ subtrees `α.subtree ε`. -/
theorem evalCode_eq_truncate_subtree (f : ι → (Fin m → X) → X) {p q : ℕ}
    (α : CodePrefix ι m (p + q)) (x : (Fin (p + q) → Fin m) → X) :
    evalCode f α x =
      evalCode f α.truncate (fun ε ↦ evalCode f (α.subtree ε) (fun δ ↦ x (Fin.append ε δ))) := by
  conv_lhs => rw [← α.graft_truncate_subtree]
  exact evalCode_graft f α.truncate α.subtree x

/-- Bottom-up leaf expansion of `Dynamics.evalCode` on `α.snoc γ`. -/
theorem evalCode_snoc (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k)
    (γ : CodeLayer ι m k) (x : (Fin (k + 1) → Fin m) → X) :
    evalCode f (α.snoc γ) x =
      evalCode f α (fun ε ↦ f (γ ε) (fun i ↦ x (Fin.snoc ε i))) := by
  rw [evalCode_eq_truncate_subtree (p := k) (q := 1) f (α.snoc γ) x, CodePrefix.truncate_snoc]
  refine congr_arg (evalCode f α) (funext fun ε ↦ ?_)
  rw [CodePrefix.subtree_snoc, evalCode_succ, CodePrefix.rootSymbol_singleton]
  refine congr_arg (f (γ ε)) (funext fun i ↦ ?_)
  rw [evalCode_zero]
  refine congr_arg x (funext fun j ↦ Fin.lastCases ?_ (fun j ↦ ?_) j)
  · have hr : Fin.last k = Fin.natAdd k (0 : Fin 1) := by ext; simp [Fin.val_natAdd]
    rw [Fin.snoc_last, hr, Fin.append_right]; rfl
  · rw [Fin.snoc_castSucc]; exact Fin.append_left ε (Fin.cons i Fin.elim0) j

/-- Classical $k$-fold composition $(g_{w_0} \circ \dots \circ g_{w_{k-1}})(x)$ of a unary map
family $g : \iota \to X \to X$ along a word $w : \mathrm{Fin}\,k \to \iota$. -/
def evalUnaryWord (g : ι → X → X) : ∀ {k : ℕ}, (Fin k → ι) → X → X
  | 0, _, x => x
  | _ + 1, w, x => g (w 0) (evalUnaryWord g (Fin.tail w) x)

lemma evalUnaryWord_zero_def (g : ι → X → X) (w : Fin 0 → ι) :
    evalUnaryWord g w = fun x : X ↦ x := rfl

@[simp, grind =] lemma evalUnaryWord_zero (g : ι → X → X) (w : Fin 0 → ι) (x : X) :
    evalUnaryWord g w x = x := rfl

lemma evalUnaryWord_succ_def (g : ι → X → X) {k : ℕ} (w : Fin (k + 1) → ι) :
    evalUnaryWord g w = fun x : X ↦ g (w 0) (evalUnaryWord g (Fin.tail w) x) := rfl

@[simp, grind =] lemma evalUnaryWord_succ (g : ι → X → X) {k : ℕ} (w : Fin (k + 1) → ι) (x : X) :
    evalUnaryWord g w x = g (w 0) (evalUnaryWord g (Fin.tail w) x) := rfl

/-- In the unary case $m = 1$, `Dynamics.evalCode` of $f_a(z) = g_a(z_0)$ reduces to
`Dynamics.evalUnaryWord` along `CodePrefix.equivUnary`. -/
theorem evalCode_unary_eq (g : ι → X → X) :
    ∀ {k : ℕ} (α : CodePrefix ι 1 k) (x : (Fin k → Fin 1) → X),
      evalCode (fun a (z : Fin 1 → X) ↦ g a (z 0)) α x =
        evalUnaryWord g (CodePrefix.equivUnary ι k α) (x (fun _ ↦ 0))
  | 0, _, x => congr_arg x (Subsingleton.elim _ _)
  | k + 1, α, x => by
    simp only [evalCode_succ, evalUnaryWord_succ]
    rw [evalCode_unary_eq g (α.child 0), ← CodePrefix.equivUnary_zero_eq_rootSymbol α,
      CodePrefix.equivUnary_child_zero]
    exact congr_arg (g _) (congr_arg _ (congr_arg x (Subsingleton.elim _ _)))

/-- Depth-$k$ cube $D_k = \{x : (\mathrm{Fin}\,k \to \mathrm{Fin}\,m) \to X \mid \forall \epsilon,
x(\epsilon) \in D\}$. -/
def cubeSet (m k : ℕ) (D : Set X) : Set ((Fin k → Fin m) → X) := {x | ∀ ε, x ε ∈ D}

lemma cubeSet_def (m k : ℕ) (D : Set X) : cubeSet m k D = {x | ∀ ε, x ε ∈ D} := rfl

@[simp, grind =] lemma mem_cubeSet_iff {k : ℕ} {D : Set X} {x : (Fin k → Fin m) → X} :
    x ∈ cubeSet m k D ↔ ∀ ε : Fin k → Fin m, x ε ∈ D := Iff.rfl

private lemma cubeSet_eq_univ_pi (m k : ℕ) (D : Set X) :
    cubeSet m k D = Set.pi Set.univ (fun _ : Fin k → Fin m ↦ D) :=
  Set.ext fun _ ↦ ⟨fun hx ε _ ↦ hx ε, fun hx ε ↦ hx ε trivial⟩

lemma cubeSet_mono {k : ℕ} {D₁ D₂ : Set X} (h : D₁ ⊆ D₂) : cubeSet m k D₁ ⊆ cubeSet m k D₂ :=
  fun _ hx ε ↦ h (hx ε)

lemma cubeSet_nonempty {k : ℕ} {D : Set X} (hD : D.Nonempty) : (cubeSet m k D).Nonempty :=
  let ⟨d, hd⟩ := hD; ⟨fun _ ↦ d, fun _ ↦ hd⟩

/-- Code cylinder image $D_\alpha = f_\alpha(D_k) \subseteq X$ under $\alpha \in {}_k\Omega$. -/
def codeImage (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k) (D : Set X) : Set X :=
  evalCode f α '' cubeSet m k D

lemma codeImage_def (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k) (D : Set X) :
    codeImage f α D = evalCode f α '' cubeSet m k D := rfl

@[simp, grind =] lemma mem_codeImage_iff (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k)
    (D : Set X) (y : X) : y ∈ codeImage f α D ↔ ∃ x ∈ cubeSet m k D, evalCode f α x = y := Iff.rfl

@[simp, grind =] lemma codeImage_zero (f : ι → (Fin m → X) → X) (α : CodePrefix ι m 0) (D : Set X) :
    codeImage f α D = D :=
  Set.ext fun y ↦ ⟨fun ⟨_, hx, hxy⟩ ↦ hxy ▸ hx Fin.elim0, fun hy ↦ ⟨fun _ ↦ y, fun _ ↦ hy, rfl⟩⟩

lemma codeImage_mono (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k) {D₁ D₂ : Set X}
    (h : D₁ ⊆ D₂) : codeImage f α D₁ ⊆ codeImage f α D₂ := image_mono (cubeSet_mono h)

lemma codeImage_nonempty (f : ι → (Fin m → X) → X) {k : ℕ} (α : CodePrefix ι m k) {D : Set X}
    (hD : D.Nonempty) : (codeImage f α D).Nonempty := (cubeSet_nonempty hD).image (evalCode f α)

/-- Diagonal union set operator $\mathcal{U}_f(S) = \bigcup_{a \in \iota} f_a(S^m)$. -/
def diagUnionMap (f : ι → (Fin m → X) → X) (S : Set X) : Set X :=
  ⋃ a : ι, f a '' Set.pi Set.univ (fun _ : Fin m ↦ S)

lemma diagUnionMap_def (f : ι → (Fin m → X) → X) (S : Set X) :
    diagUnionMap f S = ⋃ a : ι, f a '' Set.pi Set.univ (fun _ : Fin m ↦ S) := rfl

@[simp, grind =] lemma mem_diagUnionMap_iff (f : ι → (Fin m → X) → X) (S : Set X) (y : X) :
    y ∈ diagUnionMap f S ↔ ∃ (a : ι) (z : Fin m → X), (∀ i, z i ∈ S) ∧ f a z = y := by
  simp [diagUnionMap]

/-- `Dynamics.diagUnionMap f S` agrees with `Set.multiStepHutchinsonOp f (fun _ ↦ S)`. -/
theorem diagUnionMap_eq_multiStepHutchinsonOp (f : ι → (Fin m → X) → X) (S : Set X) :
    diagUnionMap f S = Set.multiStepHutchinsonOp f (fun _ ↦ S) := by
  rw [diagUnionMap_def, Set.multiStepHutchinsonOp_apply]

/-- Iterating `Dynamics.diagUnionMap f` $k$ times on $D \subseteq X$ yields
$\bigcup_{\alpha \in {}_k\Omega(\iota, m)} D_\alpha$. -/
theorem iterate_diagUnionMap_eq_iUnion_codeImage (f : ι → (Fin m → X) → X) (k : ℕ) (D : Set X) :
    (diagUnionMap f)^[k] D = ⋃ α : CodePrefix ι m k, codeImage f α D := by
  induction k with
  | zero => ext y; simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]; ext y
    simp only [mem_diagUnionMap_iff, mem_iUnion, mem_codeImage_iff, mem_cubeSet_iff]
    refine ⟨?_, fun ⟨α, x, hx, hy⟩ ↦ hy ▸ ⟨α.rootSymbol, _, fun i ↦ ⟨α.child i,
      fun ε ↦ x (Fin.cons i ε), fun ε ↦ hx (Fin.cons i ε), rfl⟩, rfl⟩⟩
    rintro ⟨a, z, hz, rfl⟩
    choose β x hx hex using hz
    refine ⟨CodePrefix.cons a β, fun ε ↦ x (ε 0) (Fin.tail ε), fun ε ↦ hx (ε 0) (Fin.tail ε), ?_⟩
    rw [evalCode_succ, CodePrefix.rootSymbol_cons]
    refine congr_arg (f a) (funext fun i ↦ ?_)
    rw [CodePrefix.child_cons]; simpa using hex i

/-- Any fixed set $\mathcal{U}_f(A) = A$ satisfies $A = \bigcup_{\alpha \in {}_k\Omega} A_\alpha$
for all $k \in \mathbb{N}$. -/
theorem eq_iUnion_codeImage_of_diagUnionMap_eq (f : ι → (Fin m → X) → X) {A : Set X}
    (hA : diagUnionMap f A = A) (k : ℕ) :
    A = ⋃ α : CodePrefix ι m k, codeImage f α A :=
  (Function.IsFixedPt.iterate hA k).symm.trans (iterate_diagUnionMap_eq_iUnion_codeImage f k A)

end ComposedTreeMaps

section UniformMultiPhi

open Set

variable {ι X : Type*} [PseudoMetricSpace X] {m : ℕ} {φ : ℝ → ℝ} {f : ι → (Fin m → X) → X}

/-- An $m$-ary family $f : \iota \to (\mathrm{Fin}\,m \to X) \to X$ on a pseudometric space $X$ is a
*uniform $\varphi$-GIFS* if $\varphi$ is a Matkowski–Rus comparison function and
$d(f_i(x), f_i(y)) \le \varphi(d(x, y))$ for all $i \in \iota$ and $x, y : \mathrm{Fin}\,m \to X$.
-/
def IsUniformMultiPhiContraction (φ : ℝ → ℝ) (f : ι → (Fin m → X) → X) : Prop :=
  IsComparisonFunction φ ∧ ∀ (i : ι) (x y : Fin m → X), dist (f i x) (f i y) ≤ φ (dist x y)

lemma isUniformMultiPhiContraction_def (φ : ℝ → ℝ) (f : ι → (Fin m → X) → X) :
    IsUniformMultiPhiContraction φ f =
      (IsComparisonFunction φ ∧ ∀ i x y, dist (f i x) (f i y) ≤ φ (dist x y)) := rfl

@[simp, grind =] lemma isUniformMultiPhiContraction_iff :
    IsUniformMultiPhiContraction φ f ↔
      IsComparisonFunction φ ∧ ∀ i x y, dist (f i x) (f i y) ≤ φ (dist x y) := Iff.rfl

lemma IsUniformMultiPhiContraction.isComparisonFunction (h : IsUniformMultiPhiContraction φ f) :
    IsComparisonFunction φ := h.1

lemma IsUniformMultiPhiContraction.dist_le (h : IsUniformMultiPhiContraction φ f) (i : ι)
    (x y : Fin m → X) : dist (f i x) (f i y) ≤ φ (dist x y) := h.2 i x y

/-- Every branch $f_i$ of a uniform $\varphi$-GIFS is a multi-step $\varphi$-contraction. -/
theorem IsUniformMultiPhiContraction.isMultiStepPhiContraction
    (h : IsUniformMultiPhiContraction φ f) (i : ι) : IsMultiStepPhiContraction φ (f i) :=
  isMultiStepPhiContraction_iff.mpr ⟨h.isComparisonFunction, h.2 i⟩

lemma IsUniformMultiPhiContraction.isGenMatkowskiContraction
    (h : IsUniformMultiPhiContraction φ f) (i : ι) : IsGenMatkowskiContraction (f i) :=
  (h.isMultiStepPhiContraction i).isGenMatkowskiContraction

/-- Every branch $f_i$ of a uniform $\varphi$-GIFS is $1$-Lipschitz on $\mathrm{Fin}\,m \to X$. -/
theorem IsUniformMultiPhiContraction.lipschitzWith_one
    (h : IsUniformMultiPhiContraction φ f) (i : ι) : LipschitzWith 1 (f i) :=
  (h.isMultiStepPhiContraction i).lipschitzWith_one

lemma IsUniformMultiPhiContraction.uniformContinuous
    (h : IsUniformMultiPhiContraction φ f) (i : ι) : UniformContinuous (f i) :=
  (h.isMultiStepPhiContraction i).uniformContinuous

/-- Every branch $f_i$ of a uniform $\varphi$-GIFS is continuous on $\mathrm{Fin}\,m \to X$. -/
theorem IsUniformMultiPhiContraction.continuous
    (h : IsUniformMultiPhiContraction φ f) (i : ι) : Continuous (f i) :=
  (h.isMultiStepPhiContraction i).continuous

lemma IsUniformMultiPhiContraction.mono {ψ : ℝ → ℝ} (h : IsUniformMultiPhiContraction φ f)
    (hψ : IsComparisonFunction ψ) (hle : ∀ t ≥ 0, φ t ≤ ψ t) :
    IsUniformMultiPhiContraction ψ f :=
  ⟨hψ, fun i x y ↦ (h.dist_le i x y).trans (hle (dist x y) dist_nonneg)⟩

lemma IsUniformMultiPhiContraction.congr {ψ : ℝ → ℝ} (h : IsUniformMultiPhiContraction φ f)
    (hφ : EqOn φ ψ (Ici 0)) : IsUniformMultiPhiContraction ψ f :=
  ⟨h.isComparisonFunction.congr hφ, fun i x y ↦ (h.dist_le i x y).trans_eq (hφ dist_nonneg)⟩

lemma isUniformMultiPhiContraction_iff_forall [Nonempty ι] :
    IsUniformMultiPhiContraction φ f ↔ ∀ i : ι, IsMultiStepPhiContraction φ (f i) := by
  refine ⟨fun h i ↦ h.isMultiStepPhiContraction i, fun h ↦ ?_⟩
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact ⟨(h i₀).isComparisonFunction, fun i x y ↦ (h i).dist_le x y⟩

/-- Over a finite nonempty alphabet $\iota$, branch comparison functions $(\varphi_i)_{i \in \iota}$
lift via `supComparison φ` to a uniform $\Phi$-GIFS. -/
theorem isUniformMultiPhiContraction_supComparison [Finite ι] [Nonempty ι] {φ : ι → ℝ → ℝ}
    (hf : ∀ i : ι, IsMultiStepPhiContraction (φ i) (f i)) :
    IsUniformMultiPhiContraction (supComparison φ) f :=
  ⟨IsComparisonFunction.supComparison fun i ↦ (hf i).isComparisonFunction,
    fun i x y ↦ ((hf i).dist_le x y).trans (le_supComparison φ i (dist x y))⟩

/-- Over a finite nonempty alphabet $\iota$, branchwise Matkowski contractivity is equivalent to
the existence of a single uniform comparison function $\varphi$. -/
theorem forall_isGenMatkowskiContraction_iff_exists_isUniformMultiPhiContraction [Finite ι]
    [Nonempty ι] :
    (∀ i : ι, IsGenMatkowskiContraction (f i)) ↔
      ∃ φ : ℝ → ℝ, IsUniformMultiPhiContraction φ f := by
  refine ⟨fun hf ↦ ?_, fun ⟨_, hφ⟩ i ↦ hφ.isGenMatkowskiContraction i⟩
  choose φ hφ using fun i ↦ isGenMatkowskiContraction_iff.mp (hf i)
  exact ⟨supComparison φ, isUniformMultiPhiContraction_supComparison hφ⟩

end UniformMultiPhi

section HyperbolicGIFS

open scoped NNReal

variable {ι X : Type*} {m : ℕ}

/-- An $m$-ary family $f : \iota \to (\mathrm{Fin}\,m \to X) \to X$ on a pseudo-extended-metric
space $X$ is *hyperbolic with contraction factor $r \in \mathbb{R}_{\ge 0}$* if $r < 1$ and each
$f_i$ is $r$-Lipschitz on $\mathrm{Fin}\,m \to X$. -/
def IsHyperbolicGIFSWith [PseudoEMetricSpace X] (r : ℝ≥0) (f : ι → (Fin m → X) → X) : Prop :=
  r < 1 ∧ ∀ i : ι, LipschitzWith r (f i)

lemma isHyperbolicGIFSWith_def [PseudoEMetricSpace X] (r : ℝ≥0) (f : ι → (Fin m → X) → X) :
    IsHyperbolicGIFSWith r f = (r < 1 ∧ ∀ i : ι, LipschitzWith r (f i)) := rfl

@[simp, grind =] lemma isHyperbolicGIFSWith_iff [PseudoEMetricSpace X] {r : ℝ≥0}
    {f : ι → (Fin m → X) → X} :
    IsHyperbolicGIFSWith r f ↔ r < 1 ∧ ∀ i : ι, LipschitzWith r (f i) := Iff.rfl

lemma IsHyperbolicGIFSWith.lt_one [PseudoEMetricSpace X] {r : ℝ≥0} {f : ι → (Fin m → X) → X}
    (h : IsHyperbolicGIFSWith r f) : r < 1 := h.1

lemma IsHyperbolicGIFSWith.lipschitzWith [PseudoEMetricSpace X] {r : ℝ≥0} {f : ι → (Fin m → X) → X}
    (h : IsHyperbolicGIFSWith r f) (i : ι) : LipschitzWith r (f i) := h.2 i

lemma IsHyperbolicGIFSWith.continuous [PseudoEMetricSpace X] {r : ℝ≥0} {f : ι → (Fin m → X) → X}
    (h : IsHyperbolicGIFSWith r f) (i : ι) : Continuous (f i) := (h.2 i).continuous

lemma IsHyperbolicGIFSWith.dist_le_mul [PseudoMetricSpace X] {r : ℝ≥0} {f : ι → (Fin m → X) → X}
    (h : IsHyperbolicGIFSWith r f) (i : ι) (x y : Fin m → X) :
    dist (f i x) (f i y) ≤ r * dist x y := (h.2 i).dist_le_mul x y

lemma isHyperbolicGIFSWith_of_dist_le [PseudoMetricSpace X] {r : ℝ} {f : ι → (Fin m → X) → X}
    (hr₀ : 0 ≤ r) (hr₁ : r < 1) (h : ∀ i x y, dist (f i x) (f i y) ≤ r * dist x y) :
    IsHyperbolicGIFSWith ⟨r, hr₀⟩ f :=
  ⟨NNReal.coe_lt_coe.mp hr₁, fun i ↦ LipschitzWith.of_dist_le_mul (h i)⟩

/-- An $m$-ary family $f : \iota \to (\mathrm{Fin}\,m \to X) \to X$ is *hyperbolic* if it is
hyperbolic with some contraction factor $r < 1$. -/
def IsHyperbolicGIFS [PseudoEMetricSpace X] (f : ι → (Fin m → X) → X) : Prop :=
  ∃ r : ℝ≥0, IsHyperbolicGIFSWith r f

lemma isHyperbolicGIFS_def [PseudoEMetricSpace X] (f : ι → (Fin m → X) → X) :
    IsHyperbolicGIFS f = ∃ r : ℝ≥0, IsHyperbolicGIFSWith r f := rfl

@[simp, grind =] lemma isHyperbolicGIFS_iff [PseudoEMetricSpace X] {f : ι → (Fin m → X) → X} :
    IsHyperbolicGIFS f ↔ ∃ r : ℝ≥0, IsHyperbolicGIFSWith r f := Iff.rfl

lemma IsHyperbolicGIFSWith.isHyperbolicGIFS [PseudoEMetricSpace X] {r : ℝ≥0}
    {f : ι → (Fin m → X) → X} (h : IsHyperbolicGIFSWith r f) : IsHyperbolicGIFS f := ⟨r, h⟩

lemma IsHyperbolicGIFS.continuous [PseudoEMetricSpace X] {f : ι → (Fin m → X) → X}
    (h : IsHyperbolicGIFS f) (i : ι) : Continuous (f i) := let ⟨_, hr⟩ := h; hr.continuous i

/-- Every GIFS hyperbolic with factor $r < 1$ on a pseudometric space is a uniform $\varphi$-GIFS
with linear comparison function $t \mapsto r t$. -/
theorem IsHyperbolicGIFSWith.isUniformMultiPhiContraction [PseudoMetricSpace X] {r : ℝ≥0}
    {f : ι → (Fin m → X) → X} (h : IsHyperbolicGIFSWith r f) :
    IsUniformMultiPhiContraction (fun t ↦ (r : ℝ) * t) f :=
  ⟨isComparisonFunction_const_mul r.coe_nonneg (by exact_mod_cast h.lt_one), h.dist_le_mul⟩

/-- Every branch of a GIFS hyperbolic with factor $r < 1$ on a pseudometric space is a generalized
Matkowski contraction of order $m$. -/
theorem IsHyperbolicGIFSWith.isGenMatkowskiContraction [PseudoMetricSpace X] {r : ℝ≥0}
    {f : ι → (Fin m → X) → X} (h : IsHyperbolicGIFSWith r f) (i : ι) :
    IsGenMatkowskiContraction (f i) :=
  h.isUniformMultiPhiContraction.isGenMatkowskiContraction i

lemma IsHyperbolicGIFS.isGenMatkowskiContraction [PseudoMetricSpace X] {f : ι → (Fin m → X) → X}
    (h : IsHyperbolicGIFS f) (i : ι) : IsGenMatkowskiContraction (f i) :=
  let ⟨_, hr⟩ := h; hr.isGenMatkowskiContraction i

end HyperbolicGIFS

section UnaryBridge

open scoped NNReal

variable {ι X : Type*}

/-- Lift a unary IFS $w : \iota \to X \to X$ to an order-$1$ GIFS via $f_i(u) := w_i(u_0)$. -/
def liftUnaryIFS (w : ι → X → X) : ι → (Fin 1 → X) → X := fun i u ↦ w i (u 0)

lemma liftUnaryIFS_def (w : ι → X → X) : liftUnaryIFS w = fun i u ↦ w i (u 0) := rfl

@[simp, grind =] lemma liftUnaryIFS_apply (w : ι → X → X) (i : ι) (u : Fin 1 → X) :
    liftUnaryIFS w i u = w i (u 0) := rfl

/-- Project an order-$1$ GIFS $f : \iota \to (\mathrm{Fin}\,1 \to X) \to X$ to a unary IFS via
$w_i(x) := f_i(r \mapsto x)$. -/
def projUnaryIFS (f : ι → (Fin 1 → X) → X) : ι → X → X := fun i x ↦ f i (fun _ ↦ x)

lemma projUnaryIFS_def (f : ι → (Fin 1 → X) → X) :
    projUnaryIFS f = fun i x ↦ f i (fun _ ↦ x) := rfl

@[simp, grind =] lemma projUnaryIFS_apply (f : ι → (Fin 1 → X) → X) (i : ι) (x : X) :
    projUnaryIFS f i x = f i (fun _ ↦ x) := rfl

private lemma projUnaryIFS_eq_presicDiag (f : ι → (Fin 1 → X) → X) (i : ι) :
    projUnaryIFS f i = presicDiag (f i) := funext fun x ↦ (presicDiag_apply (f i) x).symm

@[simp, grind =] lemma projUnaryIFS_liftUnaryIFS (w : ι → X → X) :
    projUnaryIFS (liftUnaryIFS w) = w := rfl

@[simp, grind =] lemma liftUnaryIFS_projUnaryIFS (f : ι → (Fin 1 → X) → X) :
    liftUnaryIFS (projUnaryIFS f) = f := by
  ext i u; rw [liftUnaryIFS_apply, projUnaryIFS_apply]
  exact congr_arg (f i) (funext fun j ↦ by rw [Fin.eq_zero j])

/-- Canonical equivalence between unary IFSs `ι → X → X` and order-$1$ GIFSs
`ι → (Fin 1 → X) → X`. -/
@[simps] def equivUnaryIFS (ι X : Type*) : (ι → X → X) ≃ (ι → (Fin 1 → X) → X) where
  toFun := liftUnaryIFS
  invFun := projUnaryIFS
  left_inv := projUnaryIFS_liftUnaryIFS
  right_inv := liftUnaryIFS_projUnaryIFS

lemma equivUnaryIFS_def (ι X : Type*) :
    equivUnaryIFS ι X =
      ⟨liftUnaryIFS, projUnaryIFS, projUnaryIFS_liftUnaryIFS, liftUnaryIFS_projUnaryIFS⟩ := rfl

/-- Hyperbolicity with factor $r$ is preserved and reflected by `Dynamics.liftUnaryIFS`. -/
theorem isHyperbolicGIFSWith_liftUnaryIFS_iff [PseudoEMetricSpace X] {r : ℝ≥0} {w : ι → X → X} :
    IsHyperbolicGIFSWith r (liftUnaryIFS w) ↔ IsHyperbolicIFSWith r w := by
  rw [isHyperbolicGIFSWith_iff, isHyperbolicIFSWith_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · simpa [liftUnaryIFS_apply, edist_pi_const] using h (fun _ ↦ x) (fun _ ↦ y)
  · exact (h (x 0) (y 0)).trans (mul_le_mul_right (edist_le_pi_edist x y 0) r)

/-- Hyperbolicity with factor $r$ is preserved and reflected by `Dynamics.projUnaryIFS`. -/
theorem isHyperbolicIFSWith_projUnaryIFS_iff [PseudoEMetricSpace X] {r : ℝ≥0}
    {f : ι → (Fin 1 → X) → X} :
    IsHyperbolicIFSWith r (projUnaryIFS f) ↔ IsHyperbolicGIFSWith r f := by
  rw [← isHyperbolicGIFSWith_liftUnaryIFS_iff, liftUnaryIFS_projUnaryIFS]

lemma isHyperbolicGIFS_liftUnaryIFS_iff [PseudoEMetricSpace X] {w : ι → X → X} :
    IsHyperbolicGIFS (liftUnaryIFS w) ↔ IsHyperbolicIFS w :=
  exists_congr fun _ ↦ isHyperbolicGIFSWith_liftUnaryIFS_iff

/-- A lifted $1$-ary branch `liftUnaryIFS w i` is Matkowski contractive iff `w i` is a Matkowski
$\varphi$-contraction for some $\varphi$. -/
theorem isGenMatkowskiContraction_liftUnaryIFS_iff [PseudoMetricSpace X] {w : ι → X → X} {i : ι} :
    IsGenMatkowskiContraction (liftUnaryIFS w i) ↔ ∃ φ : ℝ → ℝ, IsPhiContraction φ (w i) := by
  rw [isGenMatkowskiContraction_one_iff, ← projUnaryIFS_eq_presicDiag (liftUnaryIFS w) i,
    projUnaryIFS_liftUnaryIFS]

/-- For $m = 1$, branchwise Matkowski contractivity of $f$ is equivalent to each `projUnaryIFS f i`
being a Matkowski $\varphi$-contraction for some $\varphi$. -/
theorem forall_isGenMatkowskiContraction_one_iff [PseudoMetricSpace X]
    {f : ι → (Fin 1 → X) → X} :
    (∀ i : ι, IsGenMatkowskiContraction (f i)) ↔
      ∀ i : ι, ∃ φ : ℝ → ℝ, IsPhiContraction φ (projUnaryIFS f i) := by
  refine forall_congr' fun i ↦ ?_
  rw [isGenMatkowskiContraction_one_iff, projUnaryIFS_eq_presicDiag]

/-- Over a nonempty alphabet $\iota$, `liftUnaryIFS w` is a uniform $\varphi$-GIFS iff every `w i`
is a Matkowski $\varphi$-contraction. -/
theorem isUniformMultiPhiContraction_liftUnaryIFS_iff [PseudoMetricSpace X] [Nonempty ι]
    {φ : ℝ → ℝ} {w : ι → X → X} :
    IsUniformMultiPhiContraction φ (liftUnaryIFS w) ↔ ∀ i : ι, IsPhiContraction φ (w i) := by
  rw [isUniformMultiPhiContraction_iff_forall]
  refine forall_congr' fun i ↦ ?_
  rw [isMultiStepPhiContraction_one_iff, ← projUnaryIFS_eq_presicDiag (liftUnaryIFS w) i,
    projUnaryIFS_liftUnaryIFS]

/-- Over a nonempty alphabet $\iota$, an order-$1$ family $f$ is a uniform $\varphi$-GIFS iff every
`projUnaryIFS f i` is a Matkowski $\varphi$-contraction. -/
theorem isUniformMultiPhiContraction_one_iff [PseudoMetricSpace X] [Nonempty ι] {φ : ℝ → ℝ}
    {f : ι → (Fin 1 → X) → X} :
    IsUniformMultiPhiContraction φ f ↔ ∀ i : ι, IsPhiContraction φ (projUnaryIFS f i) := by
  rw [← isUniformMultiPhiContraction_liftUnaryIFS_iff, liftUnaryIFS_projUnaryIFS]

end UnaryBridge

section BinaryWitnesses

open scoped NNReal

/-- Nonlinear binary ($m = 2$) GIFS $f_i(u_0, u_1) = \max\bigl(\frac{|u_0|}{|u_0|+1},
\frac{|u_1|}{|u_1|+1}\bigr) + \frac{i}{2}$ on $\mathbb{R}$. -/
noncomputable def nonlinearBinaryGIFS : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun i u ↦ absDivMultiStepMap u + (i : ℝ) / 2

lemma nonlinearBinaryGIFS_def :
    nonlinearBinaryGIFS = fun (i : Fin 2) (u : Fin 2 → ℝ) ↦ absDivMultiStepMap u + (i : ℝ) / 2 :=
  rfl

@[simp, grind =] lemma nonlinearBinaryGIFS_apply (i : Fin 2) (u : Fin 2 → ℝ) :
    nonlinearBinaryGIFS i u = absDivMultiStepMap u + (i : ℝ) / 2 := rfl

/-- The two branches of `Dynamics.nonlinearBinaryGIFS` are distinct. -/
theorem nonlinearBinaryGIFS_zero_ne_one : nonlinearBinaryGIFS 0 ≠ nonlinearBinaryGIFS 1 := by
  intro h; have h0 := congr_fun h (fun _ ↦ 0); norm_num [nonlinearBinaryGIFS_apply] at h0

/-- Positive witness: `Dynamics.nonlinearBinaryGIFS` is a uniform `ratComparison`-GIFS on
$\mathbb{R}$. -/
theorem isUniformMultiPhiContraction_nonlinearBinaryGIFS :
    IsUniformMultiPhiContraction ratComparison nonlinearBinaryGIFS := by
  refine ⟨isComparisonFunction_ratComparison, fun i x y ↦ ?_⟩
  have hdist : dist (nonlinearBinaryGIFS i x) (nonlinearBinaryGIFS i y) =
      dist (absDivMultiStepMap x) (absDivMultiStepMap y) := by
    simp [nonlinearBinaryGIFS_apply, Real.dist_eq]
  rw [hdist]; exact isMultiStepPhiContraction_absDivMultiStepMap.dist_le x y

lemma isGenMatkowskiContraction_nonlinearBinaryGIFS (i : Fin 2) :
    IsGenMatkowskiContraction (nonlinearBinaryGIFS i) :=
  isUniformMultiPhiContraction_nonlinearBinaryGIFS.isGenMatkowskiContraction i

/-- Separation witness: `Dynamics.nonlinearBinaryGIFS` is not hyperbolic for any factor $r$. -/
theorem not_isHyperbolicGIFSWith_nonlinearBinaryGIFS (r : ℝ≥0) :
    ¬ IsHyperbolicGIFSWith r nonlinearBinaryGIFS := by
  intro hr
  refine not_exists_lt_one_lipschitzWith_absDivMultiStepMap ⟨r, hr.lt_one, ?_⟩
  have h0 : nonlinearBinaryGIFS 0 = absDivMultiStepMap := by ext u; simp [nonlinearBinaryGIFS_apply]
  simpa only [h0] using hr.lipschitzWith 0

/-- Separation witness: `Dynamics.nonlinearBinaryGIFS` is Matkowski contractive but not hyperbolic.
-/
theorem not_isHyperbolicGIFS_nonlinearBinaryGIFS : ¬ IsHyperbolicGIFS nonlinearBinaryGIFS :=
  fun ⟨r, hr⟩ ↦ not_isHyperbolicGIFSWith_nonlinearBinaryGIFS r hr

/-- Affine binary ($m = 2$) GIFS $g_i(u_0, u_1) = \frac{1}{4}(u_0 + u_1) + \frac{i}{2}$ on
$\mathbb{R}$. -/
noncomputable def halfBinaryGIFS : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  fun i u ↦ (1 / 4 : ℝ) * (u 0 + u 1) + (i : ℝ) / 2

lemma halfBinaryGIFS_def :
    halfBinaryGIFS = fun (i : Fin 2) (u : Fin 2 → ℝ) ↦ (1 / 4 : ℝ) * (u 0 + u 1) + (i : ℝ) / 2 :=
  rfl

@[simp, grind =] lemma halfBinaryGIFS_apply (i : Fin 2) (u : Fin 2 → ℝ) :
    halfBinaryGIFS i u = (1 / 4 : ℝ) * (u 0 + u 1) + (i : ℝ) / 2 := rfl

/-- Positive witness: `Dynamics.halfBinaryGIFS` is hyperbolic on $\mathbb{R}$ with factor $1/2$. -/
theorem isHyperbolicGIFSWith_halfBinaryGIFS : IsHyperbolicGIFSWith (1 / 2) halfBinaryGIFS := by
  refine isHyperbolicGIFSWith_of_dist_le (r := 1 / 2) (by norm_num) (by norm_num) fun i x y ↦ ?_
  have hsub : halfBinaryGIFS i x - halfBinaryGIFS i y =
      (1 / 4 : ℝ) * (x 0 - y 0) + (1 / 4 : ℝ) * (x 1 - y 1) := by
    simp only [halfBinaryGIFS_apply]; ring
  rw [Real.dist_eq, hsub]
  calc |(1 / 4 : ℝ) * (x 0 - y 0) + (1 / 4 : ℝ) * (x 1 - y 1)|
      ≤ |(1 / 4 : ℝ) * (x 0 - y 0)| + |(1 / 4 : ℝ) * (x 1 - y 1)| := abs_add_le _ _
    _ = (1 / 4 : ℝ) * dist (x 0) (y 0) + (1 / 4 : ℝ) * dist (x 1) (y 1) := by
        simp [abs_mul, Real.dist_eq]
    _ ≤ (1 / 4 : ℝ) * dist x y + (1 / 4 : ℝ) * dist x y := by
        gcongr; exacts [dist_le_pi_dist x y 0, dist_le_pi_dist x y 1]
    _ = (1 / 2 : ℝ) * dist x y := by ring

lemma isHyperbolicGIFS_halfBinaryGIFS : IsHyperbolicGIFS halfBinaryGIFS :=
  isHyperbolicGIFSWith_halfBinaryGIFS.isHyperbolicGIFS

/-- Non-contractive binary ($m = 2$) coordinate-projection system $p_i(u_0, u_1) = u_i$ on
$\mathbb{R}$. -/
def projBinaryGIFS : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i u ↦ u i

lemma projBinaryGIFS_def : projBinaryGIFS = fun (i : Fin 2) (u : Fin 2 → ℝ) ↦ u i := rfl

@[simp, grind =] lemma projBinaryGIFS_apply (i : Fin 2) (u : Fin 2 → ℝ) :
    projBinaryGIFS i u = u i := rfl

/-- Negative witness: `Dynamics.projBinaryGIFS` on $\mathbb{R}$ is not Matkowski contractive. -/
theorem not_forall_isGenMatkowskiContraction_projBinaryGIFS :
    ¬ ∀ i : Fin 2, IsGenMatkowskiContraction (projBinaryGIFS i) := by
  intro hf
  have h0 : projBinaryGIFS 0 = evalZeroMultiStepMap := by
    ext u; rw [projBinaryGIFS_apply, evalZeroMultiStepMap_apply]
  exact not_isGenMatkowskiContraction_evalZeroMultiStepMap (h0 ▸ hf 0)

lemma not_isUniformMultiPhiContraction_projBinaryGIFS (φ : ℝ → ℝ) :
    ¬ IsUniformMultiPhiContraction φ projBinaryGIFS :=
  fun h ↦ not_forall_isGenMatkowskiContraction_projBinaryGIFS h.isGenMatkowskiContraction

lemma not_isHyperbolicGIFSWith_projBinaryGIFS (r : ℝ≥0) :
    ¬ IsHyperbolicGIFSWith r projBinaryGIFS :=
  fun h ↦ not_forall_isGenMatkowskiContraction_projBinaryGIFS h.isGenMatkowskiContraction

end BinaryWitnesses

section IteratedComparisonBounds

open Filter Metric Set
open scoped Topology

variable {ι X : Type*} [PseudoMetricSpace X] {m : ℕ}

private lemma monotoneOn_iterate_Ici_zero {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) (k : ℕ) : MonotoneOn (φ^[k]) (Ici 0) := by
  induction k with
  | zero => exact monotoneOn_id
  | succ n ih =>
    intro x hx y hy hxy; simp only [Function.iterate_succ_apply']
    exact hmono (hmaps.iterate n hx) (hmaps.iterate n hy) (ih hx hy hxy)

/-- Iterated comparison contraction bound $d(f_\alpha(x), f_\alpha(y)) \le \varphi^{[k]}(d(x, y))$
for any nondecreasing self-map $\varphi$ of $[0, \infty)$ under a uniform $\varphi$-contraction
bound on the branches $f_a$. -/
theorem dist_evalCode_le {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) {f : ι → (Fin m → X) → X}
    (hf : ∀ (a : ι) (u v : Fin m → X), dist (f a u) (f a v) ≤ φ (dist u v)) :
    ∀ {k : ℕ} (α : CodePrefix ι m k) (x y : (Fin k → Fin m) → X),
      dist (evalCode f α x) (evalCode f α y) ≤ (φ^[k]) (dist x y)
  | 0, _, x, y => dist_le_pi_dist x y Fin.elim0
  | k + 1, α, x, y => by
    rw [evalCode_succ, evalCode_succ, Function.iterate_succ_apply']
    refine (hf α.rootSymbol _ _).trans (hmono dist_nonneg (hmaps.iterate k dist_nonneg) ?_)
    rw [dist_pi_le_iff (hmaps.iterate k dist_nonneg)]; intro i
    refine (dist_evalCode_le hmaps hmono hf (α.child i) _ _).trans
      (monotoneOn_iterate_Ici_zero hmaps hmono k dist_nonneg dist_nonneg ?_)
    exact (dist_pi_le_iff dist_nonneg).mpr fun ε ↦ dist_le_pi_dist x y (Fin.cons i ε)

lemma IsUniformMultiPhiContraction.dist_evalCode_le {k : ℕ} {φ : ℝ → ℝ}
    {f : ι → (Fin m → X) → X} (h : IsUniformMultiPhiContraction φ f)
    (α : CodePrefix ι m k) (x y : (Fin k → Fin m) → X) :
    dist (evalCode f α x) (evalCode f α y) ≤ (φ^[k]) (dist x y) :=
  Dynamics.dist_evalCode_le h.isComparisonFunction.mapsTo h.isComparisonFunction.monotoneOn
    h.dist_le α x y

/-- Iterated comparison cylinder diameter bound $\mathrm{diam}(D_\alpha) \le
\varphi^{[k]}(\mathrm{diam}(D))$ for any bounded subset $D \subseteq X$. -/
theorem diam_codeImage_le {k : ℕ} {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) {f : ι → (Fin m → X) → X}
    (hf : ∀ (a : ι) (u v : Fin m → X), dist (f a u) (f a v) ≤ φ (dist u v))
    (α : CodePrefix ι m k) {D : Set X} (hD : Bornology.IsBounded D) :
    diam (codeImage f α D) ≤ (φ^[k]) (diam D) := by
  refine diam_le_of_forall_dist_le (hmaps.iterate k diam_nonneg) ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  refine (dist_evalCode_le hmaps hmono hf α x y).trans
    (monotoneOn_iterate_Ici_zero hmaps hmono k dist_nonneg diam_nonneg ?_)
  exact (dist_pi_le_iff diam_nonneg).mpr fun ε ↦ dist_le_diam_of_mem hD (hx ε) (hy ε)

lemma IsUniformMultiPhiContraction.diam_codeImage_le {k : ℕ} {φ : ℝ → ℝ}
    {f : ι → (Fin m → X) → X} (h : IsUniformMultiPhiContraction φ f) (α : CodePrefix ι m k)
    {D : Set X} (hD : Bornology.IsBounded D) :
    diam (codeImage f α D) ≤ (φ^[k]) (diam D) :=
  Dynamics.diam_codeImage_le h.isComparisonFunction.mapsTo h.isComparisonFunction.monotoneOn
    h.dist_le α hD

/-- Exact iterated comparison Hausdorff bound
$d_{\mathrm{H}}(A_\alpha, D_\alpha) \le \varphi^{[k]}(d_{\mathrm{H}}(A, D))$ for nonempty compact
subsets $A, D \subseteq X$. -/
theorem hausdorffDist_codeImage_le {k : ℕ} {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) {f : ι → (Fin m → X) → X}
    (hf : ∀ (a : ι) (u v : Fin m → X), dist (f a u) (f a v) ≤ φ (dist u v))
    (α : CodePrefix ι m k) {A D : Set X} (hA : IsCompact A) (hD : IsCompact D)
    (hA_ne : A.Nonempty) (hD_ne : D.Nonempty) :
    hausdorffDist (codeImage f α A) (codeImage f α D) ≤ (φ^[k]) (hausdorffDist A D) := by
  have step : ∀ {S T : Set X}, IsCompact S → IsCompact T → S.Nonempty → T.Nonempty →
      ∀ x ∈ cubeSet m k S, ∃ y ∈ cubeSet m k T,
        dist (evalCode f α x) (evalCode f α y) ≤ (φ^[k]) (hausdorffDist S T) := by
    intro S T hSc hTc hSne hTne x hx
    choose y hy hdist using fun ε ↦ hTc.exists_infDist_eq_dist hTne (x ε)
    refine ⟨y, hy, (dist_evalCode_le hmaps hmono hf α x y).trans ?_⟩
    refine monotoneOn_iterate_Ici_zero hmaps hmono k dist_nonneg hausdorffDist_nonneg ?_
    rw [dist_pi_le_iff hausdorffDist_nonneg]; intro ε; rw [← hdist ε]
    exact infDist_le_hausdorffDist_of_mem (hx ε)
      (hausdorffEDist_ne_top_of_nonempty_of_bounded hSne hTne hSc.isBounded hTc.isBounded)
  refine hausdorffDist_le_of_mem_dist (hmaps.iterate k hausdorffDist_nonneg) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ := step hA hD hA_ne hD_ne x hx; exact ⟨evalCode f α y, ⟨y, hy, rfl⟩, hd⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hd⟩ := step hD hA hD_ne hA_ne y hy
    rw [hausdorffDist_comm] at hd; exact ⟨evalCode f α x, ⟨x, hx, rfl⟩, hd⟩

private lemma exists_evalCode_dist_le_of_lt {k : ℕ} {φ : ℝ → ℝ}
    (hmaps : MapsTo φ (Ici 0) (Ici 0)) (hmono : MonotoneOn φ (Ici 0))
    {f : ι → (Fin m → X) → X}
    (hf : ∀ (a : ι) (u v : Fin m → X), dist (f a u) (f a v) ≤ φ (dist u v))
    (α : CodePrefix ι m k) {A D : Set X} (hfin : hausdorffEDist A D ≠ ⊤)
    {r : ℝ} (hr : hausdorffDist A D < r) {x : (Fin k → Fin m) → X} (hx : x ∈ cubeSet m k A) :
    ∃ y ∈ cubeSet m k D, dist (evalCode f α x) (evalCode f α y) ≤ (φ^[k]) r := by
  have hr0 : 0 ≤ r := le_of_lt (hausdorffDist_nonneg.trans_lt hr)
  choose y hy hdist using fun ε ↦ exists_dist_lt_of_hausdorffDist_lt (hx ε) hr hfin
  exact ⟨y, hy, (dist_evalCode_le hmaps hmono hf α x y).trans
    (monotoneOn_iterate_Ici_zero hmaps hmono k dist_nonneg hr0
      ((dist_pi_le_iff hr0).mpr fun ε ↦ (hdist ε).le))⟩

/-- Strict-slack iterated comparison Hausdorff bound
$d_{\mathrm{H}}(\bigcup_{\alpha \in {}_k\Omega} A_\alpha, \bigcup_{\alpha \in {}_k\Omega} D_\alpha)
\le \varphi^{[k]}(r)$ when $d_{\mathrm{H}}^{\mathrm{e}}(A, D) \ne \infty$ and
$d_{\mathrm{H}}(A, D) < r$. -/
theorem hausdorffDist_iUnion_codeImage_le {k : ℕ} {φ : ℝ → ℝ} (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) {f : ι → (Fin m → X) → X}
    (hf : ∀ (a : ι) (u v : Fin m → X), dist (f a u) (f a v) ≤ φ (dist u v))
    {A D : Set X} (hfin : hausdorffEDist A D ≠ ⊤) {r : ℝ} (hr : hausdorffDist A D < r) :
    hausdorffDist (⋃ α : CodePrefix ι m k, codeImage f α A)
      (⋃ α : CodePrefix ι m k, codeImage f α D) ≤ (φ^[k]) r := by
  have hr0 : 0 ≤ r := le_of_lt (hausdorffDist_nonneg.trans_lt hr)
  refine hausdorffDist_le_of_mem_dist (hmaps.iterate k hr0) ?_ ?_
  · intro u hu; rcases mem_iUnion.mp hu with ⟨α, x, hx, rfl⟩
    obtain ⟨y, hy, hd⟩ := exists_evalCode_dist_le_of_lt hmaps hmono hf α hfin hr hx
    exact ⟨evalCode f α y, mem_iUnion.mpr ⟨α, y, hy, rfl⟩, hd⟩
  · intro v hv; rcases mem_iUnion.mp hv with ⟨α, y, hy, rfl⟩
    obtain ⟨x, hx, hd⟩ := exists_evalCode_dist_le_of_lt hmaps hmono hf α
      (by rwa [hausdorffEDist_comm]) (by rwa [hausdorffDist_comm]) hy
    exact ⟨evalCode f α x, mem_iUnion.mpr ⟨α, x, hx, rfl⟩, hd⟩

/-- For a uniform $\varphi$-GIFS and any bounded set $D \subseteq X$, $\mathrm{diam}(D_{\alpha_k})
\to 0$ along every sequence $\alpha_k \in {}_k\Omega(\iota, m)$. -/
theorem tendsto_diam_codeImage_zero {φ : ℝ → ℝ} {f : ι → (Fin m → X) → X}
    (h : IsUniformMultiPhiContraction φ f) (α : ∀ k : ℕ, CodePrefix ι m k)
    {D : Set X} (hD : Bornology.IsBounded D) :
    Tendsto (fun k ↦ diam (codeImage f (α k) D)) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ diam_nonneg) (fun k ↦ h.diam_codeImage_le (α k) hD)
    (h.isComparisonFunction.tendsto_iterate_of_nonneg diam_nonneg)

/-- For a uniform $\varphi$-GIFS, any nonempty bounded fixed set $A = \mathcal{U}_f(A)$, and any
nonempty bounded seed $D \subseteq X$,
$\lim_{k \to \infty} d_{\mathrm{H}}(A, \bigcup_{\alpha \in {}_k\Omega} D_\alpha) = 0$. -/
theorem tendsto_hausdorffDist_iUnion_codeImage_zero_of_fixed {φ : ℝ → ℝ} {f : ι → (Fin m → X) → X}
    (h : IsUniformMultiPhiContraction φ f) {A D : Set X} (hA_fixed : diagUnionMap f A = A)
    (hA_ne : A.Nonempty) (hD_ne : D.Nonempty) (hA_bdd : Bornology.IsBounded A)
    (hD_bdd : Bornology.IsBounded D) :
    Tendsto (fun k ↦ hausdorffDist A (⋃ α : CodePrefix ι m k, codeImage f α D)) atTop (𝓝 0) := by
  have hfin : hausdorffEDist A D ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hA_ne hD_ne hA_bdd hD_bdd
  have hr : 0 ≤ hausdorffDist A D + 1 := add_nonneg hausdorffDist_nonneg zero_le_one
  refine squeeze_zero (fun _ ↦ hausdorffDist_nonneg) (fun k ↦ ?_)
    (h.isComparisonFunction.tendsto_iterate_of_nonneg hr)
  conv_lhs => rw [eq_iUnion_codeImage_of_diagUnionMap_eq f hA_fixed k]
  exact hausdorffDist_iUnion_codeImage_le h.isComparisonFunction.mapsTo
    h.isComparisonFunction.monotoneOn h.dist_le hfin (lt_add_one _)

end IteratedComparisonBounds

section GIFSAttractorAndUnaryAgreement

open Filter Set TopologicalSpace
open scoped Topology NNReal

/-- Coercing `presicDiag (multiStepHutchinsonOp f hf) K` to `Set X` gives `diagUnionMap f K`. -/
theorem coe_presicDiag_multiStepHutchinsonOp {ι X : Type*} [TopologicalSpace X] [Finite ι]
    [Nonempty ι] {m : ℕ} (f : ι → (Fin m → X) → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) :
    (↑(presicDiag (NonemptyCompacts.multiStepHutchinsonOp f hf) K) : Set X) =
      diagUnionMap f (K : Set X) := by
  rw [presicDiag_apply, NonemptyCompacts.coe_multiStepHutchinsonOp, diagUnionMap_def]

private lemma coe_iterate_presicDiag_multiStepHutchinsonOp {ι X : Type*} [TopologicalSpace X]
    [Finite ι] [Nonempty ι] {m : ℕ} (f : ι → (Fin m → X) → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) (k : ℕ) :
    (↑((presicDiag (NonemptyCompacts.multiStepHutchinsonOp f hf))^[k] K) : Set X) =
      (diagUnionMap f)^[k] (K : Set X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coe_presicDiag_multiStepHutchinsonOp, ih]

private lemma continuous_liftUnaryIFS {ι X : Type*} [TopologicalSpace X] {w : ι → X → X}
    (hw : ∀ i : ι, Continuous (w i)) (i : ι) : Continuous (liftUnaryIFS w i) := by
  have heq : liftUnaryIFS w i = fun u : Fin 1 → X ↦ w i (u 0) := funext (liftUnaryIFS_apply w i)
  rw [heq]; exact (hw i).comp (continuous_apply 0)

private lemma presicDiag_multiStepHutchinsonOp_liftUnaryIFS {ι X : Type*} [TopologicalSpace X]
    [Finite ι] [Nonempty ι] (w : ι → X → X) (hw : ∀ i : ι, Continuous (w i))
    (K : NonemptyCompacts X) :
    presicDiag
        (NonemptyCompacts.multiStepHutchinsonOp (liftUnaryIFS w) (continuous_liftUnaryIFS hw)) K =
      hutchinsonOp w hw K := by
  refine NonemptyCompacts.ext (Set.ext fun z ↦ ?_)
  simp only [coe_presicDiag_multiStepHutchinsonOp, mem_diagUnionMap_iff, coe_hutchinsonOp,
    mem_iUnion, mem_image, SetLike.mem_coe, liftUnaryIFS_apply]
  exact exists_congr fun _ ↦
    ⟨fun ⟨u, hu, h⟩ ↦ ⟨u 0, hu 0, h⟩, fun ⟨x, hx, h⟩ ↦ ⟨fun _ ↦ x, fun _ ↦ hx, h⟩⟩

lemma IsUniformMultiPhiContraction.isMultiStepPhiContraction_multiStepHutchinsonOp
    {ι X : Type*} [MetricSpace X] [Finite ι] [Nonempty ι] {m : ℕ} {φ : ℝ → ℝ}
    {f : ι → (Fin m → X) → X} (h : IsUniformMultiPhiContraction φ f) :
    IsMultiStepPhiContraction φ (NonemptyCompacts.multiStepHutchinsonOp f h.continuous) := by
  have hsup := NonemptyCompacts.isMultiStepPhiContraction_multiStepHutchinsonOp
    (φ := fun _ : ι ↦ φ) h.isMultiStepPhiContraction
  have heq : supComparison (fun _ : ι ↦ φ) = φ := funext fun t ↦ supComparison_const φ t
  rwa [heq] at hsup

section CompleteMetric

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
  {m : ℕ}

/-- Set-level diagonal union self-similarity $\mathcal{U}_f(A_{\mathcal{F}}) = A_{\mathcal{F}}$. -/
@[simp, grind =] theorem diagUnionMap_multiStepAttractor {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) :
    diagUnionMap f (NonemptyCompacts.multiStepAttractor hf : Set X) =
      (NonemptyCompacts.multiStepAttractor hf : Set X) := by
  rw [diagUnionMap_def, NonemptyCompacts.iUnion_image_pi_multiStepAttractor]

/-- Any $A \in \mathcal{K}(X)$ with $\mathcal{U}_f(A) = A$ equals `multiStepAttractor hf`. -/
theorem eq_multiStepAttractor_of_diagUnionMap_eq {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) {A : NonemptyCompacts X}
    (hA : diagUnionMap f (A : Set X) = (A : Set X)) :
    A = NonemptyCompacts.multiStepAttractor hf :=
  NonemptyCompacts.eq_multiStepAttractor_of_isPresicFixedPoint hf
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mpr
      (NonemptyCompacts.ext ((coe_presicDiag_multiStepHutchinsonOp f _ A).trans hA)))

/-- Quantitative block Hausdorff error bound under `Dynamics.IsUniformMultiPhiContraction`:
$d_{\mathrm{H}}(K_n, A_{\mathcal{F}}) \le \varphi^{[\lfloor n / m \rfloor]}(M(K, A_{\mathcal{F}}))$.
-/
theorem dist_presicSeq_multiStepAttractor_le_iterate [NeZero m] {φ : ℝ → ℝ}
    {f : ι → (Fin m → X) → X} (h : IsUniformMultiPhiContraction φ f)
    (K : Fin m → NonemptyCompacts X) (n : ℕ) :
    dist (presicSeq (NonemptyCompacts.multiStepHutchinsonOp f h.continuous) K n)
      (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction) ≤
      (φ^[n / m]) (multiStepInitDist K
        (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction)) := by
  have hOp := h.isMultiStepPhiContraction_multiStepHutchinsonOp
  rw [hOp.eq_fixedPoint_of_isPresicFixedPoint
    (NonemptyCompacts.isPresicFixedPoint_multiStepAttractor h.isGenMatkowskiContraction)]
  exact hOp.dist_presicSeq_fixedPoint_le K n

/-- **Unary Attractor Agreement ($m = 1$)**: for any finite nonempty hyperbolic IFS $w : \iota \to X
\to X$ on a nonempty complete metric space, `multiStepAttractor` of `liftUnaryIFS w` coincides with
`hw.attractor`. -/
theorem multiStepAttractor_liftUnaryIFS_eq_attractor {w : ι → X → X} (hw : IsHyperbolicIFS w) :
    NonemptyCompacts.multiStepAttractor
        (isHyperbolicGIFS_liftUnaryIFS_iff.mpr hw).isGenMatkowskiContraction =
      hw.attractor :=
  (NonemptyCompacts.eq_multiStepAttractor_of_isPresicFixedPoint
    (isHyperbolicGIFS_liftUnaryIFS_iff.mpr hw).isGenMatkowskiContraction
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mpr
      ((presicDiag_multiStepHutchinsonOp_liftUnaryIFS w hw.continuous hw.attractor).trans
        (hutchinsonOp_attractor hw)))).symm

end CompleteMetric

end GIFSAttractorAndUnaryAgreement

section BranchFixedPoints

open Filter TopologicalSpace
open scoped Topology

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {m : ℕ}

/-- Every Matkowski-contractive $m$-ary branch $T$ on a nonempty complete metric space admits a
unique diagonal fixed point $x^* \in X$ satisfying $T(x^*, \dots, x^*) = x^*$. -/
theorem existsUnique_presicDiag_eq {T : (Fin m → X) → X} (hT : IsGenMatkowskiContraction T) :
    ∃! x : X, presicDiag T x = x := by
  simpa only [isPresicFixedPoint_iff_isFixedPt_presicDiag, Function.IsFixedPt] using
    hT.existsUnique_isPresicFixedPoint

/-- Unique diagonal fixed point $x_i^* \in X$ of the $i$-th branch $f_i$ of a Matkowski-contractive
GIFS on a nonempty complete metric space. -/
noncomputable def branchFixedPoint {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (i : ι) : X :=
  (hf i).existsUnique_isPresicFixedPoint.choose

lemma branchFixedPoint_def {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (i : ι) :
    branchFixedPoint hf i = (hf i).existsUnique_isPresicFixedPoint.choose := rfl

lemma isPresicFixedPoint_branchFixedPoint {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (i : ι) :
    IsPresicFixedPoint (f i) (branchFixedPoint hf i) :=
  (hf i).existsUnique_isPresicFixedPoint.choose_spec.1

lemma apply_const_branchFixedPoint {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (i : ι) :
    f i (fun _ ↦ branchFixedPoint hf i) = branchFixedPoint hf i :=
  isPresicFixedPoint_iff.mp (isPresicFixedPoint_branchFixedPoint hf i)

/-- `Dynamics.branchFixedPoint hf i` is a fixed point of the branch diagonal `presicDiag (f i)`. -/
@[grind =] lemma presicDiag_branchFixedPoint {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (i : ι) :
    presicDiag (f i) (branchFixedPoint hf i) = branchFixedPoint hf i := by
  rw [presicDiag_apply]; exact apply_const_branchFixedPoint hf i

/-- Uniqueness of `Dynamics.branchFixedPoint`: any $x \in X$ satisfying $f_i(x, \dots, x) = x$
equals `Dynamics.branchFixedPoint hf i`. -/
theorem eq_branchFixedPoint_of_presicDiag_eq {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) {i : ι} {x : X}
    (hx : presicDiag (f i) x = x) : x = branchFixedPoint hf i :=
  (hf i).existsUnique_isPresicFixedPoint.choose_spec.2 x
    (isPresicFixedPoint_iff_isFixedPt_presicDiag.mpr hx)

/-- **Branch Diagonal Fixed-Point Inclusion**: if $f_i(x, \dots, x) = x$ for some $i \in \iota$ in a
finite nonempty Matkowski-contractive GIFS, then $x \in A_{\mathcal{F}}$. -/
theorem mem_multiStepAttractor_of_presicDiag_eq [Finite ι] [Nonempty ι] {f : ι → (Fin m → X) → X}
    (hf : ∀ j : ι, IsGenMatkowskiContraction (f j)) {i : ι} {x : X}
    (hx : presicDiag (f i) x = x) : x ∈ NonemptyCompacts.multiStepAttractor hf := by
  let K₀ : NonemptyCompacts X := {x}
  let F := presicDiag (NonemptyCompacts.multiStepHutchinsonOp f (fun j ↦ (hf j).continuous))
  have hmem : ∀ k : ℕ, x ∈ F^[k] K₀ := fun k ↦ by
    induction k with
    | zero => simp [K₀]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← SetLike.mem_coe, coe_presicDiag_multiStepHutchinsonOp,
        mem_diagUnionMap_iff]
      exact ⟨i, fun _ ↦ x, fun _ ↦ ih, (presicDiag_apply (f i) x).symm.trans hx⟩
  let A := NonemptyCompacts.multiStepAttractor hf
  rw [← SetLike.mem_coe, A.isCompact.isClosed.mem_iff_infDist_zero A.nonempty]
  have htend : Tendsto (fun k ↦ dist (F^[k] K₀) A) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      (NonemptyCompacts.tendsto_iterate_presicDiag_multiStepHutchinsonOp hf K₀)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_)
    Metric.infDist_nonneg
  rw [NonemptyCompacts.dist_eq]
  exact Metric.infDist_le_hausdorffDist_of_mem (hmem k)
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (F^[k] K₀).nonempty A.nonempty
      (F^[k] K₀).isCompact.isBounded A.isCompact.isBounded)

/-- Every branch diagonal fixed point `branchFixedPoint hf i` lies in `multiStepAttractor hf`. -/
theorem branchFixedPoint_mem_multiStepAttractor [Finite ι] [Nonempty ι] {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (i : ι) :
    branchFixedPoint hf i ∈ NonemptyCompacts.multiStepAttractor hf :=
  mem_multiStepAttractor_of_presicDiag_eq hf (presicDiag_branchFixedPoint hf i)

end BranchFixedPoints

section CodeApproximation

open Filter Set TopologicalSpace
open scoped Topology NNReal

section Topological

variable {ι X : Type*} [TopologicalSpace X] {m : ℕ}

/-- Every composed tree map `Dynamics.evalCode f α` is continuous when each $f_i$ is continuous. -/
theorem continuous_evalCode (f : ι → (Fin m → X) → X) (hf : ∀ i : ι, Continuous (f i)) :
    ∀ {k : ℕ} (α : CodePrefix ι m k), Continuous (evalCode f α)
  | 0, α => by
    have heq : evalCode f α = fun x ↦ x Fin.elim0 := funext (evalCode_zero f α)
    rw [heq]; exact continuous_apply Fin.elim0
  | k + 1, α => by
    have heq : evalCode f α = fun x : (Fin (k + 1) → Fin m) → X ↦
        f α.rootSymbol (fun i ↦ evalCode f (α.child i) (fun ε ↦ x (Fin.cons i ε))) :=
      funext (evalCode_succ f α)
    rw [heq]
    refine (hf α.rootSymbol).comp (continuous_pi fun i ↦ (continuous_evalCode f hf (α.child i)).comp
      (continuous_pi fun ε ↦ continuous_apply (Fin.cons (α := fun _ ↦ Fin m) i ε)))

/-- Compactness of `Dynamics.codeImage f α D` for compact $D \subseteq X$ under continuous $f_i$. -/
theorem isCompact_codeImage (f : ι → (Fin m → X) → X) (hf : ∀ i : ι, Continuous (f i)) {k : ℕ}
    (α : CodePrefix ι m k) {D : Set X} (hD : IsCompact D) : IsCompact (codeImage f α D) := by
  rw [codeImage_def, cubeSet_eq_univ_pi]
  exact (isCompact_univ_pi fun _ ↦ hD).image (continuous_evalCode f hf α)

/-- Depth-$k$ code-image union $\bigcup_{\alpha \in {}_k\Omega(\iota, m)} D_\alpha$ bundled in
`TopologicalSpace.NonemptyCompacts X` for $D \in \mathcal{K}(X)$ over finite nonempty $\iota$. -/
def codeUnionCompacts [Finite ι] [Nonempty ι] (f : ι → (Fin m → X) → X)
    (hf : ∀ i : ι, Continuous (f i)) (D : NonemptyCompacts X) (k : ℕ) : NonemptyCompacts X where
  carrier := ⋃ α : CodePrefix ι m k, codeImage f α (D : Set X)
  isCompact' := isCompact_iUnion fun α ↦ isCompact_codeImage f hf α D.isCompact
  nonempty' :=
    let ⟨α₀⟩ := (inferInstance : Nonempty (CodePrefix ι m k))
    (codeImage_nonempty f α₀ D.nonempty).mono
      (subset_iUnion (fun α : CodePrefix ι m k ↦ codeImage f α (D : Set X)) α₀)

lemma codeUnionCompacts_def [Finite ι] [Nonempty ι] (f : ι → (Fin m → X) → X)
    (hf : ∀ i : ι, Continuous (f i)) (D : NonemptyCompacts X) (k : ℕ) :
    codeUnionCompacts f hf D k =
      ⟨⟨⋃ α : CodePrefix ι m k, codeImage f α (D : Set X),
          isCompact_iUnion fun α ↦ isCompact_codeImage f hf α D.isCompact⟩,
        let ⟨α₀⟩ := (inferInstance : Nonempty (CodePrefix ι m k))
        (codeImage_nonempty f α₀ D.nonempty).mono
          (subset_iUnion (fun α : CodePrefix ι m k ↦ codeImage f α (D : Set X)) α₀)⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_codeUnionCompacts [Finite ι] [Nonempty ι]
    (f : ι → (Fin m → X) → X) (hf : ∀ i : ι, Continuous (f i)) (D : NonemptyCompacts X) (k : ℕ) :
    (codeUnionCompacts f hf D k : Set X) = ⋃ α : CodePrefix ι m k, codeImage f α (D : Set X) := rfl

@[simp, grind =] lemma mem_codeUnionCompacts_iff [Finite ι] [Nonempty ι] (f : ι → (Fin m → X) → X)
    (hf : ∀ i : ι, Continuous (f i)) {D : NonemptyCompacts X} {k : ℕ} {z : X} :
    z ∈ codeUnionCompacts f hf D k ↔ ∃ α : CodePrefix ι m k, z ∈ codeImage f α (D : Set X) := by
  simp [← SetLike.mem_coe]

/-- `Dynamics.codeUnionCompacts f hf D k` coincides with `(presicDiag (multiStepHutchinsonOp f
hf))^[k] D`. -/
theorem codeUnionCompacts_eq_iterate_presicDiag [Finite ι] [Nonempty ι]
    (f : ι → (Fin m → X) → X) (hf : ∀ i : ι, Continuous (f i)) (D : NonemptyCompacts X) (k : ℕ) :
    codeUnionCompacts f hf D k =
      (presicDiag (NonemptyCompacts.multiStepHutchinsonOp f hf))^[k] D :=
  NonemptyCompacts.ext ((coe_codeUnionCompacts f hf D k).trans
    ((iterate_diagUnionMap_eq_iUnion_codeImage f k (D : Set X)).symm.trans
      (coe_iterate_presicDiag_multiStepHutchinsonOp f hf D k).symm))

end Topological

/-- Continuity of `Dynamics.evalCodeIterated f α` on `Dynamics.IteratedProduct m X k` when every
branch $f_i$ is continuous. -/
theorem continuous_evalCodeIterated {ι X : Type*} [PseudoMetricSpace X] {m k : ℕ}
    (f : ι → (Fin m → X) → X) (hf : ∀ i : ι, Continuous (f i)) (α : CodePrefix ι m k) :
    Continuous (evalCodeIterated f α) :=
  (continuous_evalCode f hf α).comp (IteratedProduct.isometryEquivFun m X k).continuous

section DiameterDecay

variable {ι X : Type*} [PseudoMetricSpace X] [Fintype ι] [Nonempty ι] {m : ℕ}

/-- Maximum cylinder diameter bound $\max_\alpha \mathrm{diam}(D_\alpha) \le
\varphi^{[k]}(\mathrm{diam}(D))$ for bounded $D \subseteq X$. -/
theorem sup_diam_codeImage_le {φ : ℝ → ℝ} {f : ι → (Fin m → X) → X}
    (h : IsUniformMultiPhiContraction φ f) (k : ℕ) {D : Set X} (hD : Bornology.IsBounded D) :
    Finset.univ.sup' Finset.univ_nonempty
        (fun α : CodePrefix ι m k ↦ Metric.diam (codeImage f α D)) ≤
      (φ^[k]) (Metric.diam D) :=
  Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ h.diam_codeImage_le α hD

/-- **Uniform Cylinder Diameter Decay**: for any Matkowski-contractive GIFS over a nonempty finite
alphabet $\iota$ and any bounded subset $D \subseteq X$,
$\lim_{k \to \infty} \max_{\alpha \in {}_k\Omega(\iota, m)} \mathrm{diam}(D_\alpha) = 0$. -/
theorem tendsto_sup_diam_codeImage_zero {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) {D : Set X} (hD : Bornology.IsBounded D) :
    Tendsto (fun k ↦ Finset.univ.sup' Finset.univ_nonempty
      (fun α : CodePrefix ι m k ↦ Metric.diam (codeImage f α D))) atTop (𝓝 0) := by
  obtain ⟨φ, hφ⟩ :=
    forall_isGenMatkowskiContraction_iff_exists_isUniformMultiPhiContraction.mp hf
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ sup_diam_codeImage_le hφ k hD)
    (hφ.isComparisonFunction.tendsto_iterate_of_nonneg Metric.diam_nonneg)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty (CodePrefix ι m k))
  exact Metric.diam_nonneg.trans
    (Finset.le_sup' (fun α : CodePrefix ι m k ↦ Metric.diam (codeImage f α D))
      (Finset.mem_univ α₀))

end DiameterDecay

section CompleteMetricApproximation

variable {ι X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] [Finite ι] [Nonempty ι]
  {m : ℕ}

/-- **Code-Prefix Self-Similarity of the GIFS Attractor**: for every depth $k \in \mathbb{N}$,
$A_{\mathcal{F}} = \bigcup_{\alpha \in {}_k\Omega(\iota, m)} (A_{\mathcal{F}})_\alpha$. -/
theorem multiStepAttractor_eq_iUnion_codeImage {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (k : ℕ) :
    (NonemptyCompacts.multiStepAttractor hf : Set X) =
      ⋃ α : CodePrefix ι m k, codeImage f α (NonemptyCompacts.multiStepAttractor hf : Set X) :=
  eq_iUnion_codeImage_of_diagUnionMap_eq f (diagUnionMap_multiStepAttractor hf) k

lemma codeImage_multiStepAttractor_subset {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) {k : ℕ} (α : CodePrefix ι m k) :
    codeImage f α (NonemptyCompacts.multiStepAttractor hf : Set X) ⊆
      (NonemptyCompacts.multiStepAttractor hf : Set X) :=
  (subset_iUnion
    (fun β : CodePrefix ι m k ↦ codeImage f β (NonemptyCompacts.multiStepAttractor hf : Set X))
    α).trans_eq (multiStepAttractor_eq_iUnion_codeImage hf k).symm

/-- Strict-slack Hausdorff bound $d_{\mathrm{H}}(A_{\mathcal{F}}, \bigcup_\alpha D_\alpha) \le
\varphi^{[k]}(s)$ for nonempty bounded $D \subseteq X$ and $s > d_{\mathrm{H}}(A_{\mathcal{F}}, D)$.
-/
theorem hausdorffDist_multiStepAttractor_iUnion_codeImage_le_of_lt {φ : ℝ → ℝ}
    {f : ι → (Fin m → X) → X} (h : IsUniformMultiPhiContraction φ f) {D : Set X}
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D) {s : ℝ}
    (hs : Metric.hausdorffDist
      (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction : Set X) D < s) (k : ℕ) :
    Metric.hausdorffDist (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction : Set X)
      (⋃ α : CodePrefix ι m k, codeImage f α D) ≤ (φ^[k]) s := by
  let A := NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction
  conv_lhs => rw [multiStepAttractor_eq_iUnion_codeImage h.isGenMatkowskiContraction k]
  exact hausdorffDist_iUnion_codeImage_le h.isComparisonFunction.mapsTo
    h.isComparisonFunction.monotoneOn h.dist_le
    (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded A.nonempty hD_ne A.isCompact.isBounded
      hD_bdd) hs

/-- Compact-seed Hausdorff bound $d_{\mathrm{H}}(A_{\mathcal{F}}, \bigcup_\alpha D_\alpha) \le
\varphi^{[k]}(d_{\mathrm{H}}(A_{\mathcal{F}}, D))$ for nonempty compact $D \subseteq X$. -/
theorem hausdorffDist_multiStepAttractor_iUnion_codeImage_le_of_isCompact {φ : ℝ → ℝ}
    {f : ι → (Fin m → X) → X} (h : IsUniformMultiPhiContraction φ f) {D : Set X}
    (hD : IsCompact D) (hD_ne : D.Nonempty) (k : ℕ) :
    Metric.hausdorffDist (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction : Set X)
      (⋃ α : CodePrefix ι m k, codeImage f α D) ≤
        (φ^[k]) (Metric.hausdorffDist
          (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction : Set X) D) := by
  let A := NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction
  conv_lhs => rw [multiStepAttractor_eq_iUnion_codeImage h.isGenMatkowskiContraction k]
  refine Metric.hausdorffDist_iUnion_le_of_le
    (fun α ↦ codeImage_nonempty f α A.nonempty) (fun α ↦ codeImage_nonempty f α hD_ne)
    (fun α ↦ (isCompact_codeImage f h.continuous α A.isCompact).isBounded)
    (fun α ↦ (isCompact_codeImage f h.continuous α hD).isBounded)
    (h.isComparisonFunction.iterate_nonneg k Metric.hausdorffDist_nonneg) fun α ↦ ?_
  exact hausdorffDist_codeImage_le h.isComparisonFunction.mapsTo h.isComparisonFunction.monotoneOn
    h.dist_le α A.isCompact hD A.nonempty hD_ne

/-- Geometric Hausdorff bound $d_{\mathrm{H}}(A_{\mathcal{F}}, \bigcup_\alpha D_\alpha) \le
r^k d_{\mathrm{H}}(A_{\mathcal{F}}, D)$ for nonempty bounded $D \subseteq X$ under
`Dynamics.IsHyperbolicGIFSWith r f`. -/
theorem hausdorffDist_multiStepAttractor_iUnion_codeImage_le_pow {r : ℝ≥0}
    {f : ι → (Fin m → X) → X} (h : IsHyperbolicGIFSWith r f) {D : Set X}
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D) (k : ℕ) :
    Metric.hausdorffDist (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction : Set X)
      (⋃ α : CodePrefix ι m k, codeImage f α D) ≤
        (r : ℝ) ^ k * Metric.hausdorffDist
          (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction : Set X) D := by
  let d₀ := Metric.hausdorffDist
    (NonemptyCompacts.multiStepAttractor h.isGenMatkowskiContraction : Set X) D
  have h1 : Tendsto (fun n : ℕ ↦ d₀ + 1 / ((n : ℝ) + 1)) atTop (𝓝 d₀) := by
    simpa using (tendsto_const_nhds (x := d₀)).add tendsto_one_div_add_atTop_nhds_zero_nat
  refine ge_of_tendsto (h1.const_mul ((r : ℝ) ^ k)) (Eventually.of_forall fun n ↦ ?_)
  have hlt : d₀ < d₀ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right d₀ (by positivity)
  simpa only [const_mul_iterate] using
    hausdorffDist_multiStepAttractor_iUnion_codeImage_le_of_lt h.isUniformMultiPhiContraction
      hD_ne hD_bdd hlt k

/-- **Strobin–Swaczyna Code-Image Hausdorff Approximation**: for any Matkowski-contractive GIFS and
any nonempty bounded seed $D \subseteq X$,
$\lim_{k \to \infty} d_{\mathrm{H}}(A_{\mathcal{F}}, \bigcup_{\alpha \in {}_k\Omega(\iota, m)}
D_\alpha) = 0$. -/
theorem tendsto_hausdorffDist_multiStepAttractor_iUnion_codeImage {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) {D : Set X} (hD_ne : D.Nonempty)
    (hD_bdd : Bornology.IsBounded D) :
    Tendsto (fun k ↦ Metric.hausdorffDist (NonemptyCompacts.multiStepAttractor hf : Set X)
      (⋃ α : CodePrefix ι m k, codeImage f α D)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ⟩ :=
    forall_isGenMatkowskiContraction_iff_exists_isUniformMultiPhiContraction.mp hf
  exact tendsto_hausdorffDist_iUnion_codeImage_zero_of_fixed hφ (diagUnionMap_multiStepAttractor hf)
    (NonemptyCompacts.multiStepAttractor hf).nonempty hD_ne
    (NonemptyCompacts.multiStepAttractor hf).isCompact.isBounded hD_bdd

/-- Hyperspace convergence of `Dynamics.codeUnionCompacts` to `multiStepAttractor hf`. -/
theorem tendsto_codeUnionCompacts {f : ι → (Fin m → X) → X}
    (hf : ∀ i : ι, IsGenMatkowskiContraction (f i)) (D : NonemptyCompacts X) :
    Tendsto (codeUnionCompacts f (fun i ↦ (hf i).continuous) D)
      atTop (𝓝 (NonemptyCompacts.multiStepAttractor hf)) := by
  have heq : codeUnionCompacts f (fun i ↦ (hf i).continuous) D =
      fun k ↦ (presicDiag
        (NonemptyCompacts.multiStepHutchinsonOp f (fun i ↦ (hf i).continuous)))^[k] D :=
    funext fun k ↦ codeUnionCompacts_eq_iterate_presicDiag f (fun i ↦ (hf i).continuous) D k
  rw [heq]
  exact NonemptyCompacts.tendsto_iterate_presicDiag_multiStepHutchinsonOp hf D

end CompleteMetricApproximation

end CodeApproximation

end Dynamics
