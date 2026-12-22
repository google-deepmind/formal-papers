module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Order.DirectedInverseSystem

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# $C^*$-Inductive Limit Cocones and Elliott's Two-Sided Approximate Intertwining Theorem

This module formalizes $C^*$-inductive limit cocones
(`PaperLib.CStarAlgebra.IsInductiveLimitCocone`), the equivalence between stagewise dense
approximation and norm-density in the inductive limit
(`PaperLib.CStarAlgebra.dense_iUnion_image_of_stageApprox`,
`PaperLib.CStarAlgebra.stageApprox_of_dense_iUnion_image`), and Elliott's two-sided approximate
intertwining theorem (`PaperLib.CStarAlgebra.IsElliottIntertwining`, stagewise forward and backward
sequences, Cauchy convergence under dense approximation, the induced isometric $*$-isomorphism
`A_inf ≃⋆ₐ[ℂ] B_inf`, stage-limit formulas, isometry, uniqueness, unitality, and the norm-dense
union variant `PaperLib.CStarAlgebra.exists_elliottIntertwiningEquiv_of_dense`), all proved under
standard Lean axioms.

## Main declarations
- `PaperLib.CStarAlgebra.IsInductiveLimitCocone`,
  `PaperLib.CStarAlgebra.isInductiveLimitCocone_iff`,
  `PaperLib.CStarAlgebra.IsInductiveLimitCocone.of_injective`,
  `PaperLib.CStarAlgebra.dense_iUnion_image_of_stageApprox`,
  `PaperLib.CStarAlgebra.stageApprox_of_dense_iUnion_image`
- `PaperLib.CStarAlgebra.IsElliottIntertwining`,
  `PaperLib.CStarAlgebra.isElliottIntertwining_iff`,
  `PaperLib.CStarAlgebra.IsElliottIntertwining.norm_forward_step_le`,
  `PaperLib.CStarAlgebra.IsElliottIntertwining.norm_backward_step_le`
- `PaperLib.CStarAlgebra.elliottForwardSeq`,
  `PaperLib.CStarAlgebra.elliottForwardSeq_of_le`,
  `PaperLib.CStarAlgebra.elliottForwardSeq_of_not_le`,
  `PaperLib.CStarAlgebra.elliottBackwardSeq`,
  `PaperLib.CStarAlgebra.elliottBackwardSeq_of_le`,
  `PaperLib.CStarAlgebra.elliottBackwardSeq_of_not_le`
- `PaperLib.CStarAlgebra.cauchySeq_elliottForwardSeq`,
  `PaperLib.CStarAlgebra.exists_tendsto_elliottForwardSeq`,
  `PaperLib.CStarAlgebra.cauchySeq_elliottBackwardSeq`,
  `PaperLib.CStarAlgebra.exists_tendsto_elliottBackwardSeq`
- `PaperLib.CStarAlgebra.exists_elliottIntertwiningEquiv`,
  `PaperLib.CStarAlgebra.elliottIntertwiningEquiv`,
  `PaperLib.CStarAlgebra.tendsto_elliottIntertwiningEquiv_apply`,
  `PaperLib.CStarAlgebra.tendsto_elliottIntertwiningEquiv_symm_apply`,
  `PaperLib.CStarAlgebra.isometry_elliottIntertwiningEquiv`,
  `PaperLib.CStarAlgebra.elliottIntertwiningEquiv_unique`,
  `PaperLib.CStarAlgebra.elliottIntertwiningEquiv_map_one`,
  `PaperLib.CStarAlgebra.exists_elliottIntertwiningEquiv_of_dense`

## References
- George A. Elliott, *On the classification of inductive limits of sequences of semisimple
  finite-dimensional algebras*, J. Algebra **38** (1976), no. 1, 29–44,
  doi:10.1016/0021-8693(76)90242-8.
- George A. Elliott, *On the classification of $C^*$-algebras of real rank zero*, J. Reine Angew.
  Math. **443** (1993), 179–219, doi:10.1515/crll.1993.443.179.
- Mikael Rørdam, Flemming Larsen, and Niels Jakob Laustsen, *An Introduction to $K$-Theory for
  $C^*$-Algebras*, London Mathematical Society Student Texts **49**, Cambridge University Press,
  2000, doi:10.1017/cbo9780511623806.
- Mikael Rørdam and Erling Størmer, *Classification of Nuclear $C^*$-Algebras. Entropy in
  Operator Algebras*, Encyclopaedia of Mathematical Sciences **126**, Springer, 2002,
  doi:10.1007/978-3-662-04825-2.
-/

public section
noncomputable section

namespace PaperLib.CStarAlgebra
open Filter
open scoped Topology

section ElliottIntertwining

section Cocone
variable {A : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)]
  {A_inf : Type*} [NonUnitalCStarAlgebra A_inf]

/-- A non-unital $C^*$-algebra `A_inf` together with stage maps `μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf` forms
a *$C^*$-inductive limit cocone* for `(A n, α m n)` if the stage maps commute with `α`, recover the
asymptotic seminorm `⨅ n : {n : ℕ // m ≤ n}, ‖α m n.1 n.2 a‖`, and have norm-dense union in
`A_inf`. -/
@[expose] def IsInductiveLimitCocone (α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n))
    (μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf) : Prop :=
  (∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : A m), μ n (α m n h a) = μ m a) ∧
    (∀ (m : ℕ) (a : A m), ‖μ m a‖ = ⨅ n : {n : ℕ // m ≤ n}, ‖α m n.val n.property a‖) ∧
    Dense (⋃ m : ℕ, Set.range (μ m))

/-- Characterization of `PaperLib.CStarAlgebra.IsInductiveLimitCocone` by compatibility, asymptotic
seminorm, and dense union. -/
@[grind =] theorem isInductiveLimitCocone_iff {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf} : IsInductiveLimitCocone α μ ↔
      (∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : A m), μ n (α m n h a) = μ m a) ∧
        (∀ (m : ℕ) (a : A m), ‖μ m a‖ = ⨅ n : {n : ℕ // m ≤ n}, ‖α m n.val n.property a‖) ∧
        Dense (⋃ m : ℕ, Set.range (μ m)) := Iff.rfl

/-- Automatic isometric criterion: if every stage $*$-homomorphism `μ n : A n →⋆ₙₐ[ℂ] A_inf` is
injective, compatible with `α`, and has norm-dense union, then `(A_inf, μ)` is automatically a
$C^*$-inductive limit cocone. -/
theorem IsInductiveLimitCocone.of_injective {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf}
    (hcompat : ∀ ⦃m n : ℕ⦄ (h : m ≤ n) (a : A m), μ n (α m n h a) = μ m a)
    (hinj : ∀ n : ℕ, Function.Injective (μ n))
    (hdense : Dense (⋃ m : ℕ, Set.range (μ m))) : IsInductiveLimitCocone α μ := by
  refine ⟨hcompat, fun m a ↦ ?_, hdense⟩
  have hconst (n : {n : ℕ // m ≤ n}) : ‖α m n.val n.property a‖ = ‖μ m a‖ := by
    rw [← NonUnitalStarAlgHom.norm_map (μ n.val) (hinj n.val), hcompat n.property a]
  have hne : Nonempty {n : ℕ // m ≤ n} := ⟨⟨m, le_rfl⟩⟩
  simp_rw [hconst, ciInf_const]

private lemma isInductiveLimitCocone_shift {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf} (hμ : IsInductiveLimitCocone α μ) :
    IsInductiveLimitCocone (fun m n h ↦ α (m + 1) (n + 1) (Nat.succ_le_succ h))
      (fun n ↦ μ (n + 1)) := by
  refine ⟨fun m n h a ↦ hμ.1 (Nat.succ_le_succ h) a, fun m a ↦ ?_,
    Dense.mono (fun _ hx ↦ ?_) hμ.2.2⟩
  · rw [hμ.2.1 (m + 1) a]
    exact (Equiv.iInf_congr
      { toFun n := ⟨n.val + 1, Nat.succ_le_succ n.property⟩
        invFun n := ⟨n.val - 1, Nat.le_sub_one_of_lt n.property⟩
        left_inv _ := Subtype.ext rfl
        right_inv n :=
          Subtype.ext (Nat.sub_add_cancel (Nat.one_le_of_lt n.property)) } fun _ ↦ rfl).symm
  · rcases Set.mem_iUnion.mp hx with ⟨m, a, rfl⟩
    exact Set.mem_iUnion.mpr ⟨m, α m (m + 1) (Nat.le_succ m) a, hμ.1 (Nat.le_succ m) a⟩

/-- If every stage element `a : A m` can be approximated arbitrarily closely in norm at some later
stage `k ≥ m` by an element of `F k`, then `⋃ n : ℕ, μ n '' F n` is norm-dense in `A_inf`. -/
theorem dense_iUnion_image_of_stageApprox {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf} {F : ∀ n, Set (A n)}
    (hμ : IsInductiveLimitCocone α μ)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ) :
    Dense (⋃ n : ℕ, μ n '' F n) := by
  rw [Metric.dense_iff]
  intro z r hr
  obtain ⟨y, hy_ball, hy⟩ := Metric.dense_iff.mp hμ.2.2 z (r / 2) (half_pos hr)
  obtain ⟨m, a, rfl⟩ := Set.mem_iUnion.mp hy
  obtain ⟨k, hmk, x, hx, hax⟩ := hF m a (r / 2) (half_pos hr)
  refine ⟨μ k x, ?_, Set.mem_iUnion.mpr ⟨k, x, hx, rfl⟩⟩
  have hdist : dist (μ k x) (μ m a) < r / 2 := by
    rw [dist_eq_norm, ← hμ.1 hmk a, ← map_sub]
    exact ((NonUnitalStarAlgHom.norm_apply_le (μ k) _).trans_eq (norm_sub_rev _ _)).trans_lt hax
  exact Metric.mem_ball.mpr ((dist_triangle (μ k x) (μ m a) z).trans_lt
    ((add_lt_add hdist (Metric.mem_ball.mp hy_ball)).trans_eq (add_halves r)))

private lemma map_mem_of_step {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    [DirectedSystem A fun m n h ↦ ⇑(α m n h)] {F : ∀ n, Set (A n)}
    (hFstep : ∀ n, α n (n + 1) (Nat.le_succ n) '' F n ⊆ F (n + 1)) {k n : ℕ} (hkn : k ≤ n)
    {x : A k} (hx : x ∈ F k) : α k n hkn x ∈ F n := by
  induction hkn with
  | refl => simpa [DirectedSystem.map_self' α] using hx
  | @step p hkp ih => exact DirectedSystem.map_map' α hkp (Nat.le_succ p) x ▸ hFstep p ⟨_, ih, rfl⟩

/-- Conversely, for a forward-invariant family `F n ⊆ A n` along a directed system `(A, α)` with
cocone `(A_inf, μ)`, norm-density of `⋃ n : ℕ, μ n '' F n` implies stagewise dense
approximation. -/
theorem stageApprox_of_dense_iUnion_image {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    [DirectedSystem A fun m n h ↦ ⇑(α m n h)] {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf} {F : ∀ n, Set (A n)}
    (hμ : IsInductiveLimitCocone α μ)
    (hFstep : ∀ n, α n (n + 1) (Nat.le_succ n) '' F n ⊆ F (n + 1))
    (hF : Dense (⋃ n : ℕ, μ n '' F n)) :
    ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ := by
  intro m a δ hδ
  obtain ⟨z, hzm, hz⟩ := Metric.dense_iff.mp hF (μ m a) (δ / 2) (half_pos hδ)
  obtain ⟨n, y, hy, rfl⟩ := Set.mem_iUnion.mp hz
  let r : ℕ := max m n
  have hmr : m ≤ r := le_max_left m n
  have hnr : n ≤ r := le_max_right m n
  let x' : A r := α n r hnr y
  have hnorm : ⨅ k : {k : ℕ // r ≤ k}, ‖α r k.val k.property (α m r hmr a - x')‖ < δ := by
    rw [← hμ.2.1 r (α m r hmr a - x'), map_sub, hμ.1 hmr a, hμ.1 hnr y, ← dist_eq_norm, dist_comm]
    exact (Metric.mem_ball.mp hzm).trans (half_lt_self hδ)
  have hne : Nonempty {k : ℕ // r ≤ k} := ⟨⟨r, le_rfl⟩⟩
  obtain ⟨⟨k, hrk⟩, hk⟩ := exists_lt_of_ciInf_lt hnorm
  refine ⟨k, hmr.trans hrk, α n k (hnr.trans hrk) y,
    map_mem_of_step hFstep (hnr.trans hrk) hy, ?_⟩
  simpa only [x', map_sub, DirectedSystem.map_map' α] using hk
end Cocone

section IntertwiningDefs
variable {A B : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (B n)]

/-- An *Elliott approximate intertwining* `(φ, ψ, F, G, ε)` between inductive sequences `(A, α)`
and `(B, β)` of non-unital $C^*$-algebras consists of stage maps `φ n : A n →⋆ₙₐ[ℂ] B n` and
`ψ n : B n →⋆ₙₐ[ℂ] A (n + 1)`, subsets `F n ⊆ A n` and `G n ⊆ B n` stable under `α`, `β`, `φ`,
`ψ`, and summable tolerances `ε n ≥ 0` bounding the triangle defects on `F n` and `G n`. -/
@[expose] def IsElliottIntertwining (α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n))
    (β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)) (φ : ∀ n, A n →⋆ₙₐ[ℂ] B n)
    (ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)) (F : ∀ n, Set (A n)) (G : ∀ n, Set (B n)) (ε : ℕ → ℝ) :
    Prop :=
  (∀ n, 0 ≤ ε n) ∧ (∀ n, α n (n + 1) (Nat.le_succ n) '' F n ⊆ F (n + 1)) ∧
    (∀ n, β n (n + 1) (Nat.le_succ n) '' G n ⊆ G (n + 1)) ∧
    (∀ n, φ n '' F n ⊆ G n) ∧ (∀ n, ψ n '' G n ⊆ F (n + 1)) ∧
    (∀ n, ∀ x ∈ F n, ‖ψ n (φ n x) - α n (n + 1) (Nat.le_succ n) x‖ ≤ ε n) ∧
    (∀ n, ∀ y ∈ G n, ‖φ (n + 1) (ψ n y) - β n (n + 1) (Nat.le_succ n) y‖ ≤ ε n) ∧ Summable ε

/-- Characterization of `PaperLib.CStarAlgebra.IsElliottIntertwining` by stage stability,
approximate triangle bounds, and summability of `ε`. -/
@[grind =] theorem isElliottIntertwining_iff {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)} {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n}
    {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)} {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ} :
    IsElliottIntertwining α β φ ψ F G ε ↔
      (∀ n, 0 ≤ ε n) ∧ (∀ n, α n (n + 1) (Nat.le_succ n) '' F n ⊆ F (n + 1)) ∧
        (∀ n, β n (n + 1) (Nat.le_succ n) '' G n ⊆ G (n + 1)) ∧
        (∀ n, φ n '' F n ⊆ G n) ∧ (∀ n, ψ n '' G n ⊆ F (n + 1)) ∧
        (∀ n, ∀ x ∈ F n, ‖ψ n (φ n x) - α n (n + 1) (Nat.le_succ n) x‖ ≤ ε n) ∧
        (∀ n, ∀ y ∈ G n, ‖φ (n + 1) (ψ n y) - β n (n + 1) (Nat.le_succ n) y‖ ≤ ε n) ∧
        Summable ε := Iff.rfl

/-- Forward step-commutativity bound `‖φ_{k+1}(α_{k,k+1}(x)) - β_{k,k+1}(φ_k(x))‖ ≤ 2 * ε k`. -/
theorem IsElliottIntertwining.norm_forward_step_le {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)} {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n}
    {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)} {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ}
    (hE : IsElliottIntertwining α β φ ψ F G ε) {k : ℕ} {x : A k} (hx : x ∈ F k) :
    ‖φ (k + 1) (α k (k + 1) (Nat.le_succ k) x) - β k (k + 1) (Nat.le_succ k) (φ k x)‖ ≤
      2 * ε k := by
  obtain ⟨_, _, _, hφF, _, hA, hB, _⟩ := hE
  have h1 := (NonUnitalStarAlgHom.norm_apply_le (φ (k + 1)) _).trans
    (norm_sub_rev (ψ k (φ k x)) (α k (k + 1) (Nat.le_succ k) x) ▸ hA k x hx)
  exact ((by rw [map_sub]; abel : φ (k + 1) (α k (k + 1) (Nat.le_succ k) x) -
      β k (k + 1) (Nat.le_succ k) (φ k x) =
      φ (k + 1) (α k (k + 1) (Nat.le_succ k) x - ψ k (φ k x)) +
        (φ (k + 1) (ψ k (φ k x)) - β k (k + 1) (Nat.le_succ k) (φ k x))) ▸ norm_add_le _ _).trans
    ((add_le_add h1 (hB k (φ k x) (hφF k ⟨x, hx, rfl⟩))).trans_eq (two_mul (ε k)).symm)

/-- Backward step-commutativity bound
`‖ψ_{k+1}(β_{k,k+1}(y)) - α_{k+1,k+2}(ψ_k(y))‖ ≤ ε_k + ε_{k+1}`. -/
theorem IsElliottIntertwining.norm_backward_step_le {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)} {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n}
    {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)} {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ}
    (hE : IsElliottIntertwining α β φ ψ F G ε) {k : ℕ} {y : B k} (hy : y ∈ G k) :
    ‖ψ (k + 1) (β k (k + 1) (Nat.le_succ k) y) -
        α (k + 1) (k + 2) (Nat.le_succ (k + 1)) (ψ k y)‖ ≤ ε k + ε (k + 1) := by
  obtain ⟨_, _, _, _, hψG, hA, hB, _⟩ := hE
  have h1 := (NonUnitalStarAlgHom.norm_apply_le (ψ (k + 1)) _).trans
    (norm_sub_rev (φ (k + 1) (ψ k y)) (β k (k + 1) (Nat.le_succ k) y) ▸ hB k y hy)
  exact ((by rw [map_sub]; abel : ψ (k + 1) (β k (k + 1) (Nat.le_succ k) y) -
      α (k + 1) (k + 2) (Nat.le_succ (k + 1)) (ψ k y) =
      ψ (k + 1) (β k (k + 1) (Nat.le_succ k) y - φ (k + 1) (ψ k y)) +
        (ψ (k + 1) (φ (k + 1) (ψ k y)) - α (k + 1) (k + 2) (Nat.le_succ (k + 1)) (ψ k y))) ▸
      norm_add_le _ _).trans (add_le_add h1 (hA (k + 1) (ψ k y) (hψG k ⟨y, hy, rfl⟩)))

private lemma isElliottIntertwining_flip {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
    {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)} {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n}
    {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)} {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ}
    (hE : IsElliottIntertwining α β φ ψ F G ε) :
    IsElliottIntertwining β (fun m n h ↦ α (m + 1) (n + 1) (Nat.succ_le_succ h))
      ψ (fun n ↦ φ (n + 1)) G (fun n ↦ F (n + 1)) (fun n ↦ ε n + ε (n + 1)) := by
  obtain ⟨hε, hαF, hβG, hφF, hψG, hA, hB, hsum⟩ := hE
  exact ⟨fun n ↦ add_nonneg (hε n) (hε (n + 1)), hβG, fun n ↦ hαF (n + 1), hψG,
    fun n ↦ hφF (n + 1), fun n y hy ↦ (hB n y hy).trans (le_add_of_nonneg_right (hε (n + 1))),
    fun n x hx ↦ (hA (n + 1) x hx).trans (le_add_of_nonneg_left (hε n)),
    hsum.add ((summable_nat_add_iff 1).mpr hsum)⟩

/-- Stagewise forward sequence `n ↦ ν_n(φ_n(α_{m,n}(a)))` (`0` for `n < m`). -/
def elliottForwardSeq (α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)) (φ : ∀ n, A n →⋆ₙₐ[ℂ] B n)
    {B_inf : Type*} [NonUnitalCStarAlgebra B_inf] (ν : ∀ n, B n →⋆ₙₐ[ℂ] B_inf)
    (m : ℕ) (a : A m) (n : ℕ) : B_inf :=
  if h : m ≤ n then ν n (φ n (α m n h a)) else 0

/-- Evaluation of `elliottForwardSeq` at stages `n ≥ m`. -/
@[simp, grind =] theorem elliottForwardSeq_of_le (α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n))
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] B n) {B_inf : Type*} [NonUnitalCStarAlgebra B_inf]
    (ν : ∀ n, B n →⋆ₙₐ[ℂ] B_inf) {m n : ℕ} (h : m ≤ n) (a : A m) :
    elliottForwardSeq α φ ν m a n = ν n (φ n (α m n h a)) := by
  simp [elliottForwardSeq, h]

/-- Evaluation of `elliottForwardSeq` at stages `n < m` (returns `0`). -/
@[simp, grind =] theorem elliottForwardSeq_of_not_le (α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n))
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] B n) {B_inf : Type*} [NonUnitalCStarAlgebra B_inf]
    (ν : ∀ n, B n →⋆ₙₐ[ℂ] B_inf) {m n : ℕ} (h : ¬ m ≤ n) (a : A m) :
    elliottForwardSeq α φ ν m a n = 0 := by
  simp [elliottForwardSeq, h]

/-- Stagewise backward sequence `n ↦ μ_{n+1}(ψ_n(β_{m,n}(b)))` (`0` for `n < m`). -/
def elliottBackwardSeq (β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)) (ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1))
    {A_inf : Type*} [NonUnitalCStarAlgebra A_inf] (μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf)
    (m : ℕ) (b : B m) (n : ℕ) : A_inf :=
  if h : m ≤ n then μ (n + 1) (ψ n (β m n h b)) else 0

/-- Evaluation of `elliottBackwardSeq` at stages `n ≥ m`. -/
@[simp, grind =] theorem elliottBackwardSeq_of_le (β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n))
    (ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)) {A_inf : Type*} [NonUnitalCStarAlgebra A_inf]
    (μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf) {m n : ℕ} (h : m ≤ n) (b : B m) :
    elliottBackwardSeq β ψ μ m b n = μ (n + 1) (ψ n (β m n h b)) := by
  simp [elliottBackwardSeq, h]

/-- Evaluation of `elliottBackwardSeq` at stages `n < m` (returns `0`). -/
@[simp, grind =] theorem elliottBackwardSeq_of_not_le (β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n))
    (ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)) {A_inf : Type*} [NonUnitalCStarAlgebra A_inf]
    (μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf) {m n : ℕ} (h : ¬ m ≤ n) (b : B m) :
    elliottBackwardSeq β ψ μ m b n = 0 := by
  simp [elliottBackwardSeq, h]
end IntertwiningDefs

section ForwardCauchy
variable {A B : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (B n)]
  {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)} [DirectedSystem A fun m n h ↦ ⇑(α m n h)]
  {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)} {B_inf : Type*} [NonUnitalCStarAlgebra B_inf]
  {ν : ∀ n, B n →⋆ₙₐ[ℂ] B_inf} {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n} {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)}
  {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ}

private lemma cauchySeq_elliottForwardSeq_of_mem (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε) {k : ℕ} {x : A k} (hx : x ∈ F k) :
    CauchySeq (elliottForwardSeq α φ ν k x) := by
  refine (cauchySeq_shift k).mp (cauchySeq_of_dist_le_of_summable (fun n ↦ 2 * ε (n + k))
    (fun n ↦ ?_) ((summable_nat_add_iff k).mpr (hE.2.2.2.2.2.2.2.mul_left 2)))
  have hn : k ≤ n + k := Nat.le_add_left k n
  have hmem : α k (n + k) hn x ∈ F (n + k) := map_mem_of_step hE.2.1 hn hx
  rw [show n + 1 + k = n + k + 1 by omega]
  simp only [hn, hn.trans (Nat.le_succ (n + k)), elliottForwardSeq_of_le]
  rw [dist_eq_norm, norm_sub_rev, ← DirectedSystem.map_map' α hn (Nat.le_succ (n + k)) x,
    ← hν.1 (Nat.le_succ (n + k)) (φ (n + k) (α k (n + k) hn x)), ← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le (ν (n + k + 1)) _).trans (hE.norm_forward_step_le hmem)

/-- Norm Cauchy property of the forward stage sequence `n ↦ ν_n(φ_n(α_{m,n}(a)))` in `B_inf`. -/
theorem cauchySeq_elliottForwardSeq (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (m : ℕ) (a : A m) : CauchySeq (elliottForwardSeq α φ ν m a) := by
  rw [Metric.cauchySeq_iff]
  intro r hr
  obtain ⟨k, hmk, x, hx, hax⟩ := hF m a (r / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp (cauchySeq_elliottForwardSeq_of_mem hν hE hx)
    (r / 3) (by positivity)
  refine ⟨max k N₀, fun p hp q hq ↦ ?_⟩
  have hkp : k ≤ p := (le_max_left k N₀).trans hp
  have hkq : k ≤ q := (le_max_left k N₀).trans hq
  have happrox (n : ℕ) (hkn : k ≤ n) :
      dist (elliottForwardSeq α φ ν m a n) (elliottForwardSeq α φ ν k x n) < r / 3 := by
    simp only [hmk.trans hkn, hkn, elliottForwardSeq_of_le]
    rw [dist_eq_norm, ← DirectedSystem.map_map' α hmk hkn a, ← map_sub, ← map_sub, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (ν n) _).trans_lt
      ((NonUnitalStarAlgHom.norm_apply_le (φ n) _).trans_lt
        ((NonUnitalStarAlgHom.norm_apply_le (α k n hkn) _).trans_lt hax))
  have hmid : dist (elliottForwardSeq α φ ν k x p) (elliottForwardSeq α φ ν k x q) < r / 3 :=
    hN₀ p ((le_max_right k N₀).trans hp) q ((le_max_right k N₀).trans hq)
  calc
    dist (elliottForwardSeq α φ ν m a p) (elliottForwardSeq α φ ν m a q)
        ≤ dist (elliottForwardSeq α φ ν m a p) (elliottForwardSeq α φ ν k x p) +
            dist (elliottForwardSeq α φ ν k x p) (elliottForwardSeq α φ ν m a q) :=
          dist_triangle _ _ _
    _ ≤ dist (elliottForwardSeq α φ ν m a p) (elliottForwardSeq α φ ν k x p) +
          (dist (elliottForwardSeq α φ ν k x p) (elliottForwardSeq α φ ν k x q) +
            dist (elliottForwardSeq α φ ν k x q) (elliottForwardSeq α φ ν m a q)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < r / 3 + (r / 3 + r / 3) := by
        rw [dist_comm (elliottForwardSeq α φ ν k x q)]
        exact add_lt_add (happrox p hkp) (add_lt_add hmid (happrox q hkq))
    _ = r := by ring

/-- Every forward stage sequence `n ↦ ν_n(φ_n(α_{m,n}(a)))` (`n ≥ m`) converges in `B_inf`. -/
theorem exists_tendsto_elliottForwardSeq (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (m : ℕ) (a : A m) :
    ∃ y : B_inf,
      Tendsto (fun n : {n : ℕ // m ≤
        n} ↦ ν n.val (φ n.val (α m n.val n.property a))) atTop (𝓝 y) := by
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_elliottForwardSeq hν hE hF m a)
  exact ⟨y, (tendsto_comp_val_Ici_atTop.mpr hy).congr fun n ↦ by simp [n.property]⟩
end ForwardCauchy

section BackwardCauchy
variable {A B : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (B n)]
  {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)}
  {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)} [DirectedSystem B fun m n h ↦ ⇑(β m n h)]
  {A_inf : Type*} [NonUnitalCStarAlgebra A_inf] {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf}
  {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n} {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)}
  {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ}

private lemma cauchySeq_elliottBackwardSeq_of_mem (hμ : IsInductiveLimitCocone α μ)
    (hE : IsElliottIntertwining α β φ ψ F G ε) {k : ℕ} {y : B k} (hy : y ∈ G k) :
    CauchySeq (elliottBackwardSeq β ψ μ k y) := by
  refine (cauchySeq_shift k).mp (cauchySeq_of_dist_le_of_summable
    (fun n ↦ ε (n + k) + ε (n + k + 1)) (fun n ↦ ?_) ((summable_nat_add_iff k).mpr
      (hE.2.2.2.2.2.2.2.add ((summable_nat_add_iff 1).mpr hE.2.2.2.2.2.2.2))))
  have hn : k ≤ n + k := Nat.le_add_left k n
  have hmem : β k (n + k) hn y ∈ G (n + k) := map_mem_of_step hE.2.2.1 hn hy
  rw [show n + 1 + k = n + k + 1 by omega]
  simp only [hn, hn.trans (Nat.le_succ (n + k)), elliottBackwardSeq_of_le]
  rw [dist_eq_norm, norm_sub_rev, ← DirectedSystem.map_map' β hn (Nat.le_succ (n + k)) y,
    ← hμ.1 (Nat.le_succ (n + k + 1)) (ψ (n + k) (β k (n + k) hn y)), ← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le (μ (n + k + 2)) _).trans
    (hE.norm_backward_step_le hmem)

/-- Norm Cauchy property of the backward stage sequence `n ↦ μ_{n+1}(ψ_n(β_{m,n}(b)))` in
`A_inf`. -/
theorem cauchySeq_elliottBackwardSeq (hμ : IsInductiveLimitCocone α μ)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ)
    (m : ℕ) (b : B m) : CauchySeq (elliottBackwardSeq β ψ μ m b) := by
  rw [Metric.cauchySeq_iff]
  intro r hr
  obtain ⟨k, hmk, y, hy, hby⟩ := hG m b (r / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp (cauchySeq_elliottBackwardSeq_of_mem hμ hE hy)
    (r / 3) (by positivity)
  refine ⟨max k N₀, fun p hp q hq ↦ ?_⟩
  have hkp : k ≤ p := (le_max_left k N₀).trans hp
  have hkq : k ≤ q := (le_max_left k N₀).trans hq
  have happrox (n : ℕ) (hkn : k ≤ n) :
      dist (elliottBackwardSeq β ψ μ m b n) (elliottBackwardSeq β ψ μ k y n) < r / 3 := by
    simp only [hmk.trans hkn, hkn, elliottBackwardSeq_of_le]
    rw [dist_eq_norm, ← DirectedSystem.map_map' β hmk hkn b, ← map_sub, ← map_sub, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (μ (n + 1)) _).trans_lt
      ((NonUnitalStarAlgHom.norm_apply_le (ψ n) _).trans_lt
        ((NonUnitalStarAlgHom.norm_apply_le (β k n hkn) _).trans_lt hby))
  have hmid : dist (elliottBackwardSeq β ψ μ k y p) (elliottBackwardSeq β ψ μ k y q) < r / 3 :=
    hN₀ p ((le_max_right k N₀).trans hp) q ((le_max_right k N₀).trans hq)
  calc
    dist (elliottBackwardSeq β ψ μ m b p) (elliottBackwardSeq β ψ μ m b q)
        ≤ dist (elliottBackwardSeq β ψ μ m b p) (elliottBackwardSeq β ψ μ k y p) +
            dist (elliottBackwardSeq β ψ μ k y p) (elliottBackwardSeq β ψ μ m b q) :=
          dist_triangle _ _ _
    _ ≤ dist (elliottBackwardSeq β ψ μ m b p) (elliottBackwardSeq β ψ μ k y p) +
          (dist (elliottBackwardSeq β ψ μ k y p) (elliottBackwardSeq β ψ μ k y q) +
            dist (elliottBackwardSeq β ψ μ k y q) (elliottBackwardSeq β ψ μ m b q)) :=
        add_le_add le_rfl (dist_triangle _ _ _)
    _ < r / 3 + (r / 3 + r / 3) := by
        rw [dist_comm (elliottBackwardSeq β ψ μ k y q)]
        exact add_lt_add (happrox p hkp) (add_lt_add hmid (happrox q hkq))
    _ = r := by ring

/-- Every backward stage sequence `n ↦ μ_{n+1}(ψ_n(β_{m,n}(b)))` (`n ≥ m`) converges in `A_inf`. -/
theorem exists_tendsto_elliottBackwardSeq (hμ : IsInductiveLimitCocone α μ)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ)
    (m : ℕ) (b : B m) :
    ∃ x : A_inf,
      Tendsto (fun n : {n : ℕ // m ≤
        n} ↦ μ (n.val + 1) (ψ n.val (β m n.val n.property b))) atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_elliottBackwardSeq hμ hE hG m b)
  exact ⟨x, (tendsto_comp_val_Ici_atTop.mpr hx).congr fun n ↦ by simp [n.property]⟩
end BackwardCauchy

section OneSidedHom
variable {A B : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (B n)]
  {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)} [DirectedSystem A fun m n h ↦ ⇑(α m n h)]
  {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)}
  {A_inf B_inf : Type*} [NonUnitalCStarAlgebra A_inf] [NonUnitalCStarAlgebra B_inf]
  {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf} {ν : ∀ n, B n →⋆ₙₐ[ℂ] B_inf}
  {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n} {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)}
  {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ}

private def elliottForwardLim (α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n))
    (φ : ∀ n, A n →⋆ₙₐ[ℂ] B n) (ν : ∀ n, B n →⋆ₙₐ[ℂ] B_inf) (m : ℕ) (a : A m) : B_inf :=
  limUnder atTop (elliottForwardSeq α φ ν m a)

private lemma tendsto_elliottForwardLim
    (hν : IsInductiveLimitCocone β ν) (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (m : ℕ) (a : A m) :
    Tendsto (elliottForwardSeq α φ ν m a) atTop (𝓝 (elliottForwardLim α φ ν m a)) :=
  (cauchySeq_elliottForwardSeq hν hE hF m a).tendsto_limUnder

private lemma norm_elliottForwardLim_le
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (m : ℕ) (a : A m) :
    ‖elliottForwardLim α φ ν m a‖ ≤ ‖μ m a‖ := by
  rw [hμ.2.1 m a]
  have hne : Nonempty {r : ℕ // m ≤ r} := ⟨⟨m, le_rfl⟩⟩
  refine le_ciInf fun r ↦ le_of_tendsto (tendsto_elliottForwardLim hν hE hF m a).norm
    (eventually_atTop.mpr ⟨r.val, fun n hnr ↦ ?_⟩)
  simp only [r.property.trans hnr, elliottForwardSeq_of_le,
    ← DirectedSystem.map_map' α r.property hnr a]
  exact (NonUnitalStarAlgHom.norm_apply_le (ν n) _).trans <|
    (NonUnitalStarAlgHom.norm_apply_le (φ n) _).trans
      (NonUnitalStarAlgHom.norm_apply_le (α r.val n hnr) _)

private lemma elliottForwardLim_map_sub
    (hν : IsInductiveLimitCocone β ν) (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    {m₁ m₂ : ℕ} (a₁ : A m₁) (a₂ : A m₂) :
    elliottForwardLim α φ ν (max m₁ m₂)
        (α m₁ (max m₁ m₂) (le_max_left m₁ m₂) a₁ - α m₂ (max m₁ m₂) (le_max_right m₁ m₂) a₂) =
      elliottForwardLim α φ ν m₁ a₁ - elliottForwardLim α φ ν m₂ a₂ :=
  tendsto_nhds_unique (tendsto_elliottForwardLim hν hE hF _ _) <|
    ((tendsto_elliottForwardLim hν hE hF m₁ a₁).sub
      (tendsto_elliottForwardLim hν hE hF m₂ a₂)).congr' <|
      eventually_atTop.mpr ⟨max m₁ m₂, fun _ hnr ↦ by
        simp [hnr, (le_max_left m₁ m₂).trans hnr, (le_max_right m₁ m₂).trans hnr,
          DirectedSystem.map_map' α]⟩

private lemma exists_elliottForwardHom
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ) :
    ∃ Φ : A_inf →⋆ₙₐ[ℂ] B_inf, ∀ (m : ℕ) (a : A m),
      Tendsto (elliottForwardSeq α φ ν m a) atTop (𝓝 (Φ (μ m a))) := by
  let S : Set A_inf := ⋃ m : ℕ, Set.range (μ m)
  have hdense : Dense S := hμ.2.2
  have hmemS (m : ℕ) (a : A m) : μ m a ∈ S := Set.mem_iUnion.mpr ⟨m, a, rfl⟩
  let f₀ : S → B_inf := fun x ↦
    elliottForwardLim α φ ν (Set.mem_iUnion.mp x.property).choose
      (Set.mem_iUnion.mp x.property).choose_spec.choose
  have hcongr {m₁ m₂ : ℕ} {a₁ : A m₁} {a₂ : A m₂} (heq : μ m₁ a₁ = μ m₂ a₂) :
      elliottForwardLim α φ ν m₁ a₁ = elliottForwardLim α φ ν m₂ a₂ := by
    rw [← sub_eq_zero, ← elliottForwardLim_map_sub hν hE hF a₁ a₂]
    refine norm_le_zero_iff.mp ((norm_elliottForwardLim_le hμ hν hE hF _ _).trans ?_)
    rw [map_sub, hμ.1 (le_max_left m₁ m₂) a₁, hμ.1 (le_max_right m₁ m₂) a₂, heq, sub_self,
      norm_zero]
  have hf₀_eq (m : ℕ) (a : A m) : f₀ ⟨μ m a, hmemS m a⟩ = elliottForwardLim α φ ν m a :=
    hcongr (Set.mem_iUnion.mp (hmemS m a)).choose_spec.choose_spec
  have hf₀_lip : LipschitzWith 1 f₀ := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    obtain ⟨m₁, a₁, hx₁⟩ := Set.mem_iUnion.mp x₁.property; obtain ⟨m₂, a₂, hx₂⟩ :=
      Set.mem_iUnion.mp x₂.property
    rw [show x₁ = ⟨μ m₁ a₁, hmemS m₁ a₁⟩ from Subtype.ext hx₁.symm,
      show x₂ = ⟨μ m₂ a₂, hmemS m₂ a₂⟩ from Subtype.ext hx₂.symm, hf₀_eq, hf₀_eq, dist_eq_norm,
      ← elliottForwardLim_map_sub hν hE hF a₁ a₂]
    refine (norm_elliottForwardLim_le hμ hν hE hF _ _).trans ?_
    rw [map_sub, hμ.1 (le_max_left m₁ m₂) a₁, hμ.1 (le_max_right m₁ m₂) a₂, NNReal.coe_one,
      one_mul, Subtype.dist_eq, dist_eq_norm]
  let Φ : A_inf → B_inf := hdense.extend f₀
  have hΦ_cont : Continuous Φ :=
    (hdense.uniformContinuous_extend hf₀_lip.uniformContinuous).continuous
  have hΦ_stage (m : ℕ) (a : A m) : Φ (μ m a) = elliottForwardLim α φ ν m a := by
    change hdense.extend f₀ (⟨μ m a, hmemS m a⟩ : S).val = _
    rw [hdense.extend_of_ind hf₀_lip.uniformContinuous, hf₀_eq]
  have hbin (opA : A_inf → A_inf → A_inf) (opB : B_inf → B_inf → B_inf)
      (hcontA : Continuous (Function.uncurry opA)) (hcontB : Continuous (Function.uncurry opB))
      (hstage : ∀ x ∈ S, ∀ y ∈ S, Φ (opA x y) = opB (Φ x) (Φ y)) (x y : A_inf) :
      Φ (opA x y) = opB (Φ x) (Φ y) :=
    eqOn_closure₂ (f := fun x y ↦ Φ (opA x y)) (g := fun x y ↦ opB (Φ x) (Φ y)) hstage
      (hΦ_cont.comp hcontA) (hcontB.comp ((hΦ_cont.comp continuous_fst).prodMk
        (hΦ_cont.comp continuous_snd))) x (hdense x) y (hdense y)
  have hunary (opA : A_inf → A_inf) (opB : B_inf → B_inf) (hcA : Continuous opA)
      (hcB : Continuous opB) (hstage : ∀ x ∈ S, Φ (opA x) = opB (Φ x)) (x : A_inf) :
      Φ (opA x) = opB (Φ x) :=
    congrFun (Continuous.ext_on hdense (hΦ_cont.comp hcA) (hcB.comp hΦ_cont) hstage) x
  refine ⟨{ toFun := Φ
            map_zero' := by
              rw [← map_zero (μ 0), hΦ_stage 0 0]
              exact tendsto_nhds_unique (tendsto_elliottForwardLim hν hE hF 0 0) <|
                tendsto_const_nhds.congr' <| eventually_atTop.mpr ⟨0, fun _ hn ↦ by simp [hn]⟩
            map_add' := hbin (· + ·) (· + ·) continuous_add continuous_add fun _ hx _ hy ↦ by
              obtain ⟨m₁, a₁, rfl⟩ := Set.mem_iUnion.mp hx
              obtain ⟨m₂, a₂, rfl⟩ := Set.mem_iUnion.mp hy
              let r := max m₁ m₂
              rw [← hμ.1 (le_max_left m₁ m₂) a₁, ← hμ.1 (le_max_right m₁ m₂) a₂, ← map_add,
                hΦ_stage, hΦ_stage, hΦ_stage]
              exact tendsto_nhds_unique (tendsto_elliottForwardLim hν hE hF r _) <|
                ((tendsto_elliottForwardLim hν hE hF r _).add
                  (tendsto_elliottForwardLim hν hE hF r _)).congr' <|
                  eventually_atTop.mpr ⟨r, fun _ hnr ↦ by simp [hnr]⟩
            map_mul' := hbin (· * ·) (· * ·) continuous_mul continuous_mul fun _ hx _ hy ↦ by
              obtain ⟨m₁, a₁, rfl⟩ := Set.mem_iUnion.mp hx
              obtain ⟨m₂, a₂, rfl⟩ := Set.mem_iUnion.mp hy
              let r := max m₁ m₂
              rw [← hμ.1 (le_max_left m₁ m₂) a₁, ← hμ.1 (le_max_right m₁ m₂) a₂, ← map_mul,
                hΦ_stage, hΦ_stage, hΦ_stage]
              exact tendsto_nhds_unique (tendsto_elliottForwardLim hν hE hF r _) <|
                ((tendsto_elliottForwardLim hν hE hF r _).mul
                  (tendsto_elliottForwardLim hν hE hF r _)).congr' <|
                  eventually_atTop.mpr ⟨r, fun _ hnr ↦ by simp [hnr]⟩
            map_smul' c := hunary (c • ·) (c • ·) (continuous_const_smul c)
              (continuous_const_smul c) fun _ hx₀ ↦ by
                obtain ⟨m, a, rfl⟩ := Set.mem_iUnion.mp hx₀; rw [← map_smul, hΦ_stage, hΦ_stage]
                exact tendsto_nhds_unique (tendsto_elliottForwardLim hν hE hF m _) <|
                  ((tendsto_elliottForwardLim hν hE hF m a).const_smul c).congr' <|
                    eventually_atTop.mpr ⟨m, fun _ hmn ↦ by simp [hmn]⟩
            map_star' := hunary star star continuous_star continuous_star fun _ hx₀ ↦ by
              obtain ⟨m, a, rfl⟩ := Set.mem_iUnion.mp hx₀; rw [← map_star, hΦ_stage, hΦ_stage]
              exact tendsto_nhds_unique (tendsto_elliottForwardLim hν hE hF m _) <|
                (tendsto_elliottForwardLim hν hE hF m a).star.congr' <|
                  eventually_atTop.mpr ⟨m, fun _ hmn ↦ by simp [hmn, map_star]⟩ },
    fun m a ↦ hΦ_stage m a ▸ tendsto_elliottForwardLim hν hE hF m a⟩

variable [DirectedSystem B fun m n h ↦ ⇑(β m n h)]

private lemma left_inv_of_stage_tendsto
    (hμ : IsInductiveLimitCocone α μ) (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    {Φ : A_inf →⋆ₙₐ[ℂ] B_inf} {Ψ : B_inf →⋆ₙₐ[ℂ] A_inf}
    (hΦ : ∀ (m : ℕ) (a : A m), Tendsto (elliottForwardSeq α φ ν m a) atTop (𝓝 (Φ (μ m a))))
    (hΨ : ∀ (m : ℕ) (b : B m), Tendsto (elliottBackwardSeq β ψ μ m b) atTop (𝓝 (Ψ (ν m b))))
    (x : A_inf) : Ψ (Φ x) = x := by
  have hΦ_cont : Continuous Φ :=
    (AddMonoidHomClass.lipschitz_of_bound Φ 1 fun a ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Φ a).continuous
  have hΨ_cont : Continuous Ψ :=
    (AddMonoidHomClass.lipschitz_of_bound Ψ 1 fun b ↦ by
      simpa using NonUnitalStarAlgHom.norm_apply_le Ψ b).continuous
  refine congrFun (Continuous.ext_on (dense_iUnion_image_of_stageApprox hμ hF)
    (hΨ_cont.comp hΦ_cont) continuous_id fun _ hx₀ ↦ ?_) x
  obtain ⟨m, a, ha, rfl⟩ := Set.mem_iUnion.mp hx₀; dsimp
  refine tendsto_nhds_unique ((hΨ_cont.tendsto _).comp (hΦ m a)) ?_
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hsum2 := hE.2.2.2.2.2.2.2.add ((summable_nat_add_iff 1).mpr hE.2.2.2.2.2.2.2)
  have htail0 : Tendsto (fun k ↦ ∑' j, (ε (j + k) + ε (j + k + 1))) atTop (𝓝 0) :=
    tendsto_sum_nat_add fun n ↦ ε n + ε (n + 1)
  obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp htail0 (δ / 2) (half_pos hδ)
  obtain ⟨K₂, hK₂⟩ :=
    Metric.tendsto_atTop.mp hE.2.2.2.2.2.2.2.tendsto_atTop_zero (δ / 2) (half_pos hδ)
  refine ⟨max m (max K₁ K₂), fun k hk ↦ ?_⟩
  have hmk : m ≤ k := (le_max_left _ _).trans hk
  let xk : A k := α m k hmk a
  have hxk : xk ∈ F k := map_mem_of_step hE.2.1 hmk ha
  let yk : B k := φ k xk
  have hyk : yk ∈ G k := hE.2.2.2.1 k ⟨xk, hxk, rfl⟩
  change dist (Ψ (elliottForwardSeq α φ ν m a k)) (μ m a) < δ
  rw [show elliottForwardSeq α φ ν m a k = ν k yk by simp [hmk, yk, xk]]
  let u : ℕ → A_inf := fun j ↦ elliottBackwardSeq β ψ μ k yk (j + k)
  have hu_step (j : ℕ) : dist (u j) (u (j + 1)) ≤ ε (j + k) + ε (j + k + 1) := by
    have hkj : k ≤ j + k := Nat.le_add_left k j
    have hmemj : β k (j + k) hkj yk ∈ G (j + k) := map_mem_of_step hE.2.2.1 hkj hyk
    rw [show u (j + 1) = elliottBackwardSeq β ψ μ k yk ((j + k) + 1) from
      congrArg (elliottBackwardSeq β ψ μ k yk) (by omega)]
    simp only [u, hkj, Nat.le_succ_of_le hkj, elliottBackwardSeq_of_le]
    rw [dist_eq_norm, norm_sub_rev, ← DirectedSystem.map_map' β hkj (Nat.le_succ (j + k)) yk,
      ← hμ.1 (Nat.le_succ (j + k + 1)) (ψ (j + k) (β k (j + k) hkj yk)), ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (μ (j + k + 2)) _).trans
      (hE.norm_backward_step_le hmemj)
  have hd1 := dist_le_tsum_of_dist_le_of_tendsto₀ _ hu_step
    ((summable_nat_add_iff k).mpr hsum2) ((hΨ k yk).comp (tendsto_add_atTop_nat k))
  have hu0 : u 0 = μ (k + 1) (ψ k yk) := by
    rw [show u 0 = elliottBackwardSeq β ψ μ k yk k from
      congrArg (elliottBackwardSeq β ψ μ k yk) (Nat.zero_add k)]
    simp [DirectedSystem.map_self' β]
  rw [hu0, dist_comm] at hd1
  have hd2 : dist (μ (k + 1) (ψ k yk)) (μ m a) ≤ ε k := by
    rw [← hμ.1 hmk a, ← hμ.1 (Nat.le_succ k) xk, dist_eq_norm, ← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (μ (k + 1)) _).trans (hE.2.2.2.2.2.1 k xk hxk)
  have hlt1 : ∑' j, (ε (j + k) + ε (j + k + 1)) < δ / 2 := by
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (tsum_nonneg fun j ↦
      add_nonneg (hE.1 (j + k)) (hE.1 (j + k + 1)))] using
      hK₁ k (((le_max_left _ _).trans (le_max_right _ _)).trans hk)
  have hlt2 : ε k < δ / 2 := by
    simpa [Real.dist_0_eq_abs, abs_of_nonneg (hE.1 k)] using
      hK₂ k (((le_max_right _ _).trans (le_max_right _ _)).trans hk)
  exact (dist_triangle _ _ _).trans_lt ((add_le_add hd1 hd2).trans_lt
    ((add_lt_add hlt1 hlt2).trans_eq (add_halves δ)))

/-- Existence of the isometric $*$-isomorphism induced by an Elliott approximate intertwining,
together with its forward and backward stage-limit formulas. -/
theorem exists_elliottIntertwiningEquiv
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ) :
    ∃ e : A_inf ≃⋆ₐ[ℂ] B_inf,
      (∀ (m : ℕ) (a : A m), Tendsto (elliottForwardSeq α φ ν m a) atTop (𝓝 (e (μ m a)))) ∧
      (∀ (m : ℕ) (b : B m),
        Tendsto (elliottBackwardSeq β ψ μ m b) atTop (𝓝 (e.symm (ν m b)))) := by
  let α' : ∀ m n, m ≤ n → (A (m + 1) →⋆ₙₐ[ℂ] A (n + 1)) :=
    fun m n h ↦ α (m + 1) (n + 1) (Nat.succ_le_succ h)
  have hdir' : DirectedSystem (fun n ↦ A (n + 1)) (fun m n h ↦ ⇑(α' m n h)) :=
    { map_self _ x := DirectedSystem.map_self' α x
      map_map {_ _ _} hij hjk x :=
        DirectedSystem.map_map' α (Nat.succ_le_succ hij) (Nat.succ_le_succ hjk) x }
  obtain ⟨Φ, hΦ⟩ := exists_elliottForwardHom hμ hν hE hF
  obtain ⟨Ψ, hΨ⟩ := exists_elliottForwardHom (A := B) (B := fun n ↦ A (n + 1))
    (α := β) (β := α') (μ := ν) (ν := fun n ↦ μ (n + 1)) (φ := ψ) (ψ := fun n ↦ φ (n + 1))
    (F := G) (G := fun n ↦ F (n + 1)) (ε := fun n ↦ ε n + ε (n + 1))
    hν (isInductiveLimitCocone_shift hμ) (isElliottIntertwining_flip hE) hG
  have hΦ_shift (m : ℕ) (a : A (m + 1)) :
      Tendsto (elliottBackwardSeq α' (fun n ↦ φ (n + 1)) ν m a) atTop (𝓝 (Φ (μ (m + 1) a))) :=
    ((hΦ (m + 1) a).comp (tendsto_add_atTop_nat 1)).congr' <| eventually_atTop.mpr ⟨m, fun _ hmn ↦
      by simp [hmn, Nat.succ_le_succ hmn, α']⟩
  exact ⟨{ toFun := Φ, invFun := Ψ, left_inv := left_inv_of_stage_tendsto hμ hE hF hΦ hΨ
           right_inv := left_inv_of_stage_tendsto (A := B) (B := fun n ↦ A (n + 1))
             (α := β) (β := α') (μ := ν) (ν := fun n ↦ μ (n + 1)) (φ := ψ)
             (ψ := fun n ↦ φ (n + 1)) (F := G) (G := fun n ↦ F (n + 1))
             (ε := fun n ↦ ε n + ε (n + 1)) hν (isElliottIntertwining_flip hE) hG hΨ hΦ_shift
           map_mul' := map_mul Φ, map_add' := map_add Φ
           map_smul' := map_smul Φ, map_star' := map_star Φ }, hΦ, hΨ⟩

/-- **Elliott's Two-Sided Approximate Intertwining Isomorphism**: under stagewise dense
approximation, an Elliott approximate intertwining between two inductive sequences of non-unital
$C^*$-algebras induces a canonical isometric $*$-isomorphism `A_inf ≃⋆ₐ[ℂ] B_inf`. -/
def elliottIntertwiningEquiv
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ) :
    A_inf ≃⋆ₐ[ℂ] B_inf :=
  (exists_elliottIntertwiningEquiv hμ hν hE hF hG).choose

/-- Forward stage-limit characterization of `elliottIntertwiningEquiv`:
`Φ (μ_m a) = lim_{n → ∞} ν_n (φ_n (α_{m, n} a))`. -/
theorem tendsto_elliottIntertwiningEquiv_apply
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ)
    (m : ℕ) (a : A m) :
    Tendsto (fun n : {n : ℕ // m ≤ n} ↦ ν n.val (φ n.val (α m n.val n.property a))) atTop
      (𝓝 (elliottIntertwiningEquiv hμ hν hE hF hG (μ m a))) :=
  (tendsto_comp_val_Ici_atTop.mpr
    ((exists_elliottIntertwiningEquiv hμ hν hE hF hG).choose_spec.1 m a)).congr fun n ↦ by
    simp [n.property]

/-- Inverse stage-limit characterization of `elliottIntertwiningEquiv.symm`:
`Φ⁻¹ (ν_m b) = lim_{n → ∞} μ_{n+1} (ψ_n (β_{m, n} b))`. -/
theorem tendsto_elliottIntertwiningEquiv_symm_apply
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ)
    (m : ℕ) (b : B m) :
    Tendsto (fun n : {n : ℕ // m ≤ n} ↦ μ (n.val + 1) (ψ n.val (β m n.val n.property b))) atTop
      (𝓝 ((elliottIntertwiningEquiv hμ hν hE hF hG).symm (ν m b))) :=
  (tendsto_comp_val_Ici_atTop.mpr
    ((exists_elliottIntertwiningEquiv hμ hν hE hF hG).choose_spec.2 m b)).congr fun n ↦ by
    simp [n.property]

/-- `elliottIntertwiningEquiv` is an isometry. -/
theorem isometry_elliottIntertwiningEquiv
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ) :
    Isometry (elliottIntertwiningEquiv hμ hν hE hF hG) :=
  StarAlgEquiv.isometry (elliottIntertwiningEquiv hμ hν hE hF hG)

/-- Uniqueness of the Elliott intertwining isomorphism: any continuous map `g : A_inf → B_inf`
satisfying the forward stage-limit formula coincides with `elliottIntertwiningEquiv`. -/
theorem elliottIntertwiningEquiv_unique
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ)
    {g : A_inf → B_inf} (hg_cont : Continuous g)
    (hg_stage : ∀ (m : ℕ) (a : A m),
      Tendsto (fun n : {n : ℕ // m ≤
        n} ↦ ν n.val (φ n.val (α m n.val n.property a))) atTop (𝓝 (g (μ m a)))) :
    g = elliottIntertwiningEquiv hμ hν hE hF hG := by
  refine Continuous.ext_on hμ.2.2 hg_cont
    (StarAlgEquiv.isometry (elliottIntertwiningEquiv hμ hν hE hF hG)).continuous fun _ hx₀ ↦ ?_
  obtain ⟨m, a, rfl⟩ := Set.mem_iUnion.mp hx₀
  have hne : Nonempty {n : ℕ // m ≤ n} := ⟨⟨m, le_rfl⟩⟩
  have hdir : IsDirected {n : ℕ // m ≤ n} (· ≤ ·) :=
    ⟨fun i j ↦ ⟨⟨max i.val j.val, i.property.trans (le_max_left _ _)⟩, le_max_left _ _,
      le_max_right _ _⟩⟩
  exact tendsto_nhds_unique (hg_stage m a)
    (tendsto_elliottIntertwiningEquiv_apply hμ hν hE hF hG m a)

/-- Elliott's two-sided approximate intertwining theorem under norm-dense unions `⋃ n, μ n '' F n`
and `⋃ n, ν n '' G n` in `A_inf` and `B_inf`, yielding a $*$-isomorphism with the forward and
backward stage-limit formulas. -/
theorem exists_elliottIntertwiningEquiv_of_dense
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : Dense (⋃ n : ℕ, μ n '' F n)) (hG : Dense (⋃ n : ℕ, ν n '' G n)) :
    ∃ e : A_inf ≃⋆ₐ[ℂ] B_inf,
      (∀ (m : ℕ) (a : A m), Tendsto (elliottForwardSeq α φ ν m a) atTop (𝓝 (e (μ m a)))) ∧
      (∀ (m : ℕ) (b : B m),
        Tendsto (elliottBackwardSeq β ψ μ m b) atTop (𝓝 (e.symm (ν m b)))) :=
  exists_elliottIntertwiningEquiv hμ hν hE
    (stageApprox_of_dense_iUnion_image hμ hE.2.1 hF)
    (stageApprox_of_dense_iUnion_image hν hE.2.2.1 hG)
end OneSidedHom

/-- Unitality of `elliottIntertwiningEquiv`: whenever the limit $C^*$-algebras `A_inf` and `B_inf`
are unital, the $*$-isomorphism `elliottIntertwiningEquiv` maps `1` to `1` (`A_inf ≃⋆ₐ[ℂ] B_inf`
preserves multiplicative identities of unital algebras, even for non-unital stage algebras). -/
@[simp, grind =] theorem elliottIntertwiningEquiv_map_one
    {A B : ℕ → Type*} [∀ n, NonUnitalCStarAlgebra (A n)] [∀ n, NonUnitalCStarAlgebra (B n)]
    {α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n)} [DirectedSystem A fun m n h ↦ ⇑(α m n h)]
    {β : ∀ m n, m ≤ n → (B m →⋆ₙₐ[ℂ] B n)} [DirectedSystem B fun m n h ↦ ⇑(β m n h)]
    {A_inf B_inf : Type*} [CStarAlgebra A_inf] [CStarAlgebra B_inf]
    {μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf} {ν : ∀ n, B n →⋆ₙₐ[ℂ] B_inf}
    {φ : ∀ n, A n →⋆ₙₐ[ℂ] B n} {ψ : ∀ n, B n →⋆ₙₐ[ℂ] A (n + 1)}
    {F : ∀ n, Set (A n)} {G : ∀ n, Set (B n)} {ε : ℕ → ℝ}
    (hμ : IsInductiveLimitCocone α μ) (hν : IsInductiveLimitCocone β ν)
    (hE : IsElliottIntertwining α β φ ψ F G ε)
    (hF : ∀ m (a : A m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : A k), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ)
    (hG : ∀ m (b : B m) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (y : B k), y ∈ G k ∧ ‖β m k hmk b - y‖ < δ) :
    elliottIntertwiningEquiv hμ hν hE hF hG 1 = 1 :=
  map_one (elliottIntertwiningEquiv hμ hν hE hF hG)
end ElliottIntertwining

section Witnesses
-- On the nontrivial $C^*$-algebra $\mathbb{C}$, the constant identity inductive system equipped
-- with zero stage maps `μ_n = 0` fails `IsInductiveLimitCocone`.
example :
    ¬ IsInductiveLimitCocone (fun _ _ _ ↦ NonUnitalStarAlgHom.id ℂ ℂ)
        (fun _ : ℕ ↦ (0 : ℂ →⋆ₙₐ[ℂ] ℂ)) := by
  rintro ⟨_, hnorm, _⟩
  have h := hnorm 0 (1 : ℂ)
  have hne : Nonempty {n : ℕ // 0 ≤ n} := ⟨⟨0, le_rfl⟩⟩
  simp at h

-- `[Nontrivial]` negative witness for `IsInductiveLimitCocone` on $\mathbb{C}$.
example :
    ∃ (α : ∀ m n : ℕ, m ≤ n → (ℂ →⋆ₙₐ[ℂ] ℂ)) (μ : ℕ → ℂ →⋆ₙₐ[ℂ] ℂ),
      Nontrivial ℂ ∧ DirectedSystem (fun _ : ℕ ↦ ℂ) (fun m n h ↦ ⇑(α m n h)) ∧
      ¬ IsInductiveLimitCocone α μ := by
  refine ⟨fun _ _ _ ↦ NonUnitalStarAlgHom.id ℂ ℂ, fun _ ↦ 0, inferInstance,
    { map_self _ _ := rfl, map_map {_ _ _} _ _ _ := rfl }, ?_⟩
  rintro ⟨_, hnorm, _⟩
  have h := hnorm 0 (1 : ℂ)
  have hne : Nonempty {n : ℕ // 0 ≤ n} := ⟨⟨0, le_rfl⟩⟩
  simp at h

-- On $\mathbb{C}$, constant non-summable tolerances `ε_n = 1` fail `IsElliottIntertwining` even
-- for commuting identity stage maps.
example :
    ¬ IsElliottIntertwining (fun _ _ _ ↦ NonUnitalStarAlgHom.id ℂ ℂ)
        (fun _ _ _ ↦ NonUnitalStarAlgHom.id ℂ ℂ) (fun _ ↦ NonUnitalStarAlgHom.id ℂ ℂ)
        (fun _ ↦ NonUnitalStarAlgHom.id ℂ ℂ) (fun _ ↦ Set.univ) (fun _ ↦ Set.univ)
        (fun _ ↦ (1 : ℝ)) :=
  fun hE ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hE.2.2.2.2.2.2.2.tendsto_atTop_zero)

-- `[Nontrivial]` negative witness for `IsElliottIntertwining` on $\mathbb{C} \times \mathbb{C}$,
-- failing finite-stage approximate commutativity at $n = 0$ even with summable tolerances.
example :
    let α : ∀ m n : ℕ, m ≤ n → ((ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ × ℂ) :=
      fun _ _ _ ↦ NonUnitalStarAlgHom.id ℂ (ℂ × ℂ)
    ∃ (φ ψ : ℕ → (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ × ℂ) (F : ℕ → Set (ℂ × ℂ)) (ε : ℕ → ℝ),
      Nontrivial (ℂ × ℂ) ∧ DirectedSystem (fun _ : ℕ ↦ ℂ × ℂ) (fun m n h ↦ ⇑(α m n h)) ∧
      Summable ε ∧ ¬ IsElliottIntertwining α α φ ψ F F ε := by
  intro α
  refine ⟨fun _ ↦ (NonUnitalStarAlgHom.inl ℂ ℂ ℂ).comp (NonUnitalStarAlgHom.fst ℂ ℂ ℂ),
    fun _ ↦ NonUnitalStarAlgHom.id ℂ (ℂ × ℂ), fun _ ↦ Set.univ, fun n ↦ (1 / 2 : ℝ) ^ (n + 1),
    inferInstance, { map_self _ _ := rfl, map_map {_ _ _} _ _ _ := rfl },
    (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num)),
    fun hE ↦ ?_⟩
  have h0 := hE.2.2.2.2.2.1 0 (0, 1) (Set.mem_univ _)
  have hnorm :
      ‖NonUnitalStarAlgHom.id ℂ (ℂ × ℂ)
          (((NonUnitalStarAlgHom.inl ℂ ℂ ℂ).comp (NonUnitalStarAlgHom.fst ℂ ℂ ℂ)) (0, 1)) -
        α 0 1 (Nat.le_succ 0) (0, 1)‖ = 1 := by
    simp [α, Prod.norm_def]
  rw [hnorm] at h0
  norm_num at h0

-- Genuine `[Nontrivial]` non-strictly-commuting Elliott approximate intertwining on
-- $\mathbb{C} \times \mathbb{C}$ with strictly proper dense subsets
-- `F_n = {(x, y) | (∃ p q : ℚ, x = p + q * I) ∧ ‖y‖ ≤ (1 / 2) ^ n}`: exact stage exhaustion
-- fails at `(Real.sqrt 2, 0)`, while stagewise dense approximation, norm-density in the limit,
-- `IsElliottIntertwining`, and `exists_elliottIntertwiningEquiv_of_dense` all hold.
example :
    let α : ∀ m n : ℕ, m ≤ n → ((ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ × ℂ) := fun m n _ ↦
      if m = n then NonUnitalStarAlgHom.id ℂ (ℂ × ℂ)
      else (NonUnitalStarAlgHom.inl ℂ ℂ ℂ).comp (NonUnitalStarAlgHom.fst ℂ ℂ ℂ)
    let μ : ℕ → (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ := fun _ ↦ NonUnitalStarAlgHom.fst ℂ ℂ ℂ
    ∃ (φ ψ : ℕ → (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ × ℂ) (F : ℕ → Set (ℂ × ℂ)) (ε : ℕ → ℝ),
      Nontrivial (ℂ × ℂ) ∧ DirectedSystem (fun _ : ℕ ↦ ℂ × ℂ) (fun m n h ↦ ⇑(α m n h)) ∧
      IsInductiveLimitCocone α μ ∧ IsElliottIntertwining α α φ ψ F F ε ∧
      ¬ (∀ m (a : ℂ × ℂ), ∃ (k : ℕ) (hmk : m ≤ k), α m k hmk a ∈ F k) ∧
      (∀ m (a : ℂ × ℂ) (δ : ℝ), 0 < δ →
        ∃ (k : ℕ) (hmk : m ≤ k) (x : ℂ × ℂ), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ) ∧
      Dense (⋃ n : ℕ, μ n '' F n) ∧
      (∀ n, 0 < ε n) ∧ ψ 0 (φ 0 (0, 1)) ≠ (0, 1) ∧
      ∃ e : ℂ ≃⋆ₐ[ℂ] ℂ,
        (∀ (m : ℕ) (a : ℂ × ℂ),
          Filter.Tendsto (elliottForwardSeq α φ μ m a) Filter.atTop (𝓝 (e (μ m a)))) ∧
        (∀ (m : ℕ) (b : ℂ × ℂ),
          Filter.Tendsto (elliottBackwardSeq α ψ μ m b) Filter.atTop (𝓝 (e.symm (μ m b)))) := by
  intro α μ
  let p₁ : (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ × ℂ :=
    (NonUnitalStarAlgHom.inl ℂ ℂ ℂ).comp (NonUnitalStarAlgHom.fst ℂ ℂ ℂ)
  let φ : ℕ → (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ × ℂ := fun _ ↦ NonUnitalStarAlgHom.id ℂ (ℂ × ℂ)
  let ψ : ℕ → (ℂ × ℂ) →⋆ₙₐ[ℂ] ℂ × ℂ := fun _ ↦ p₁
  let F : ℕ → Set (ℂ × ℂ) :=
    fun n ↦ {z : ℂ × ℂ | (∃ p q : ℚ, z.1 = ↑p + ↑q * Complex.I) ∧ ‖z.2‖ ≤ (1 / 2 : ℝ) ^ n}
  let ε : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hDir : DirectedSystem (fun _ : ℕ ↦ ℂ × ℂ) (fun m n h ↦ ⇑(α m n h)) :=
    { map_self _ _ := by simp [α]
      map_map {_ _ _} _ _ _ := by dsimp [α]; split_ifs <;> first | rfl | omega }
  have hcocone : IsInductiveLimitCocone α μ := by
    refine ⟨fun _ _ _ _ ↦ by dsimp [α, μ]; split_ifs <;> rfl, fun m a ↦ ?_,
      dense_iff_closure_eq.mpr <| Set.eq_univ_iff_forall.mpr fun z ↦
        subset_closure (Set.mem_iUnion.mpr ⟨0, (z, 0), rfl⟩)⟩
    have hne : Nonempty {n : ℕ // m ≤ n} := ⟨⟨m, le_rfl⟩⟩
    refine le_antisymm (le_ciInf fun n ↦ by dsimp [α, μ]; split_ifs <;> simp [Prod.norm_def]) ?_
    exact ciInf_le_of_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
      ⟨m + 1, Nat.le_succ m⟩ (by simp [α, μ, Prod.norm_def])
  have hzero (n : ℕ) (x : ℂ × ℂ) : ψ n (φ n x) - α n (n + 1) (Nat.le_succ n) x = 0 := by
    simp [φ, ψ, p₁, α]
  have hzero' (n : ℕ) (y : ℂ × ℂ) : φ (n + 1) (ψ n y) - α n (n + 1) (Nat.le_succ n) y = 0 := by
    simp [φ, ψ, p₁, α]
  have hE : IsElliottIntertwining α α φ ψ F F ε := by
    refine ⟨fun _ ↦ by positivity, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_,
      fun n x _ ↦ ?_, fun n y _ ↦ ?_, summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, by simp [α]⟩
      simpa [α] using hz.1
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, by simp [α]⟩
      simpa [α] using hz.1
    · rintro _ ⟨x, hx, rfl⟩; exact hx
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, by simp [ψ, p₁]⟩
      simpa [ψ, p₁] using hz.1
    · rw [hzero n x, norm_zero]; dsimp [ε]; positivity
    · rw [hzero' n y, norm_zero]; dsimp [ε]; positivity
  have hnot_exact : ¬ (∀ m (a : ℂ × ℂ), ∃ (k : ℕ) (hmk : m ≤ k), α m k hmk a ∈ F k) := by
    intro hex
    obtain ⟨k, _, hk⟩ := hex 0 ((Real.sqrt 2 : ℂ), 0)
    have hre : (α 0 k (Nat.zero_le k) ((Real.sqrt 2 : ℂ), 0)).1 = (Real.sqrt 2 : ℂ) := by
      dsimp [α]; split_ifs <;> rfl
    rw [Set.mem_ofPred_eq, hre] at hk
    obtain ⟨p, q, hpq⟩ := hk.1
    have hsqrt : Real.sqrt 2 = p := by
      have := congrArg Complex.re hpq
      simpa using this
    have hp2 : p ^ 2 = 2 := by
      have : ((p : ℝ) ^ 2) = 2 := by
        rw [← hsqrt, Real.sq_sqrt (by norm_num)]
      exact_mod_cast this
    have hdvd : (p.num : ℤ) ^ 2 = 2 * (p.den : ℤ) ^ 2 := by
      have hp' : (p.num : ℚ) ^ 2 = 2 * (p.den : ℚ) ^ 2 := by
        have hden : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
        rw [← Rat.num_div_den p, div_pow, div_eq_iff (pow_ne_zero 2 hden)] at hp2
        exact hp2
      exact_mod_cast hp'
    have hcop : Nat.Coprime p.num.natAbs p.den := p.reduced
    have hdvd_nat : p.num.natAbs ^ 2 = 2 * p.den ^ 2 := by
      have : ((p.num.natAbs : ℤ) ^ 2) = 2 * (p.den : ℤ) ^ 2 := by
        simpa [Int.natAbs_sq] using hdvd
      exact_mod_cast this
    have h2_num : 2 ∣ p.num.natAbs :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨p.den ^ 2, hdvd_nat⟩
    have hdvd2 : p.den ^ 2 = 2 * (p.num.natAbs / 2) ^ 2 := by
      obtain ⟨m, hm⟩ := h2_num
      have hmul : 2 * p.den ^ 2 = 2 * (2 * m ^ 2) := by
        calc
          2 * p.den ^ 2 = p.num.natAbs ^ 2 := hdvd_nat.symm
          _ = (2 * m) ^ 2 := by rw [hm]
          _ = 2 * (2 * m ^ 2) := by ring
      have hm_eq : p.num.natAbs / 2 = m := by omega
      rw [hm_eq]
      omega
    have h2_den : 2 ∣ p.den :=
      Nat.Prime.dvd_of_dvd_pow Nat.prime_two ⟨(p.num.natAbs / 2) ^ 2, hdvd2⟩
    have h2_gcd : 2 ∣ Nat.gcd p.num.natAbs p.den := Nat.dvd_gcd h2_num h2_den
    rw [hcop] at h2_gcd
    norm_num at h2_gcd
  have happrox : ∀ m (a : ℂ × ℂ) (δ : ℝ), 0 < δ →
      ∃ (k : ℕ) (hmk : m ≤ k) (x : ℂ × ℂ), x ∈ F k ∧ ‖α m k hmk a - x‖ < δ := by
    intro m a δ hδ
    obtain ⟨p, hp⟩ := exists_rat_btwn (show a.1.re - δ / 2 < a.1.re by linarith)
    obtain ⟨q, hq⟩ := exists_rat_btwn (show a.1.im - δ / 2 < a.1.im by linarith)
    refine ⟨m + 1, Nat.le_succ m, (↑p + ↑q * Complex.I, 0),
      ⟨⟨p, q, rfl⟩, by simp⟩, ?_⟩
    have hdiff1 : a.1 - (↑p + ↑q * Complex.I) =
        ((a.1.re - p : ℝ) : ℂ) + ((a.1.im - q : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hnorm1 : ‖a.1 - (↑p + ↑q * Complex.I)‖ < δ := by
      rw [hdiff1]
      have hre : ‖((a.1.re - p : ℝ) : ℂ)‖ < δ / 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      have him : ‖((a.1.im - q : ℝ) : ℂ) * Complex.I‖ < δ / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
        constructor <;> linarith
      exact (norm_add_le _ _).trans_lt ((add_lt_add hre him).trans_eq (add_halves δ))
    have hsub : α m (m + 1) (Nat.le_succ m) a - (↑p + ↑q * Complex.I, 0) =
        (a.1 - (↑p + ↑q * Complex.I), 0) := by
      ext <;> simp [α]
    rw [hsub, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact hnorm1
  have hdense : Dense (⋃ n : ℕ, μ n '' F n) := dense_iUnion_image_of_stageApprox hcocone happrox
  exact ⟨φ, ψ, F, ε, inferInstance, hDir, hcocone, hE, hnot_exact, happrox, hdense,
    fun _ ↦ by dsimp [ε]; positivity, fun h ↦ one_ne_zero (congrArg Prod.snd h).symm,
    exists_elliottIntertwiningEquiv_of_dense hcocone hcocone hE hdense hdense⟩
end Witnesses
end PaperLib.CStarAlgebra
