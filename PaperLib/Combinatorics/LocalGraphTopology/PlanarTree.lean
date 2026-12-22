module

public import PaperLib.Combinatorics.ExtremalGraphTheory.InfinitePlanarity
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Locally Finite Planarity of Locally Finite Trees

Every locally finite tree `T` (connected, acyclic, with finite `T.neighborSet v` at every vertex
`v`) admits a locally finite topological planar drawing in `ℂ`, hence is topologically planar and
Kuratowski-planar.

The embedding roots `T` at an arbitrary vertex `r₀`, stratifies vertices by graph distance
`T.dist r₀ v`, and recursively assigns each vertex `v` an open angular wedge
`(a(v), b(v)) ⊆ (0, π)` by subdividing the wedge of its unique parent uniformly among the finite
set of children. Placing `v` at `T.dist r₀ v · exp(i · (a(v) + b(v)) / 2)` and connecting each
parent `u` to each child `v` by the polar curve
`t ↦ (T.dist r₀ u + t) · exp(i · ((1 - t) θ(u) + t θ(v)))` yields a planar drawing whose radial
shells keep every unit ball intersecting only finitely many depth levels.

As an explicit infinite positive witness, the infinite rooted binary tree `binaryTreeGraph` on
`List Bool` is shown to be a locally finite tree and therefore locally finitely planar,
topologically planar, and Kuratowski-planar.

## Main declarations

- `SimpleGraph.IsTree.isLocallyFinitePlanar`: every locally finite tree admits a locally finite
  planar drawing in `ℂ`.
- `SimpleGraph.IsTree.isTopologicallyPlanar`: every locally finite tree is topologically planar.
- `SimpleGraph.IsTree.isKuratowskiPlanar`: every locally finite tree is Kuratowski-planar.
- `SimpleGraph.binaryTreeGraph`, `SimpleGraph.binaryTreeGraph_def`,
  `SimpleGraph.binaryTreeGraph_adj`: the infinite rooted binary tree on `List Bool`.
- `SimpleGraph.binaryTreeGraph_isTree`, `SimpleGraph.binaryTreeGraph_neighborSet_finite`:
  verification that `binaryTreeGraph` is a locally finite tree.
- `SimpleGraph.binaryTreeGraph_isLocallyFinitePlanar`,
  `SimpleGraph.binaryTreeGraph_isTopologicallyPlanar`,
  `SimpleGraph.binaryTreeGraph_isKuratowskiPlanar`: concrete infinite locally finite planar tree
  witnesses.

## References

* Florian Lehner, *A note on classes of subgraphs of locally finite graphs*, arXiv:2205.12824
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Complex Function Set

/-! ### Polar coordinate and polar arc helpers -/

private noncomputable def polarPt (r θ : ℝ) : ℂ :=
  (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

private lemma norm_polarPt {r θ : ℝ} (hr : 0 ≤ r) : ‖polarPt r θ‖ = r := by
  simp [polarPt, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

private lemma polarPt_eq_iff {r₁ r₂ θ₁ θ₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (hθ₁ : θ₁ ∈ Set.Icc 0 Real.pi) (hθ₂ : θ₂ ∈ Set.Icc 0 Real.pi) :
    polarPt r₁ θ₁ = polarPt r₂ θ₂ ↔ r₁ = r₂ ∧ θ₁ = θ₂ := by
  constructor
  · intro h
    have hr : r₁ = r₂ := by
      have hn := congrArg norm h
      rwa [norm_polarPt hr₁.le, norm_polarPt hr₂] at hn
    subst hr
    have hne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ hne h
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      have hre := congrArg Complex.re hexp
      simpa [Complex.exp_ofReal_mul_I_re] using hre
    exact ⟨rfl, Real.strictAntiOn_cos.injOn hθ₁ hθ₂ hcos⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private noncomputable def polarPath (r : ℕ) (θ₁ θ₂ : ℝ) :
    _root_.Path (polarPt (r : ℝ) θ₁) (polarPt ((r + 1 : ℕ) : ℝ) θ₂) where
  toFun t := polarPt ((r : ℝ) + (t : ℝ)) ((1 - (t : ℝ)) * θ₁ + (t : ℝ) * θ₂)
  continuous_toFun := by
    unfold polarPt
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_ofReal.comp (continuous_const.add continuous_subtypeVal)
    · refine Complex.continuous_exp.comp (Continuous.mul ?_ continuous_const)
      exact Complex.continuous_ofReal.comp
        (((continuous_const.sub continuous_subtypeVal).mul continuous_const).add
          (continuous_subtypeVal.mul continuous_const))
  source' := by simp [polarPt]
  target' := by simp [polarPt]

private lemma norm_polarPath (r : ℕ) (θ₁ θ₂ : ℝ) (t : unitInterval) :
    ‖polarPath r θ₁ θ₂ t‖ = (r : ℝ) + (t : ℝ) := by
  apply norm_polarPt
  have ht : 0 ≤ (t : ℝ) := t.property.1
  positivity

private lemma polarPath_injective (r : ℕ) (θ₁ θ₂ : ℝ) : Injective (polarPath r θ₁ θ₂) := by
  intro t₁ t₂ h
  have hn := congrArg norm h
  rw [norm_polarPath, norm_polarPath] at hn
  exact Subtype.ext (add_left_cancel hn)

/-! ### Rooted tree depth, parent uniqueness, and level finiteness -/

section RootedTree

variable {V : Type*} {T : SimpleGraph V}

private lemma tree_path_length_eq_dist (hT : T.IsTree) {r₀ v : V} (p : T.Path r₀ v) :
    p.val.length = T.dist r₀ v := by
  classical
  refine le_antisymm ?_ (dist_le p.val)
  obtain ⟨q, hq⟩ := hT.connected.exists_walk_length_eq_dist r₀ v
  have hpq : p = q.toPath := (hT.isAcyclic.subsingleton_path r₀ v).elim p q.toPath
  rw [hpq, ← hq]
  exact q.length_bypass_le_length

private lemma tree_adj_dist (hT : T.IsTree) (r₀ : V) {u v : V} (huv : T.Adj u v) :
    T.dist r₀ v = T.dist r₀ u + 1 ∨ T.dist r₀ u = T.dist r₀ v + 1 := by
  classical
  let pu : T.Path r₀ u := (hT.connected r₀ u).some.toPath
  let pv : T.Path r₀ v := (hT.connected r₀ v).some.toPath
  have hdu : pu.val.length = T.dist r₀ u := tree_path_length_eq_dist hT pu
  have hdv : pv.val.length = T.dist r₀ v := tree_path_length_eq_dist hT pv
  by_cases hmem : u ∈ pv.val.support
  · left
    have hcat := hT.isAcyclic.path_concat pu.property pv.property huv hmem
    rw [← hdv, ← hdu, hcat, Walk.length_concat]
  · right
    have hvmem : v ∈ pu.val.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pu.property pv.property huv hmem
    have hcat := hT.isAcyclic.path_concat pv.property pu.property huv.symm hvmem
    rw [← hdu, ← hdv, hcat, Walk.length_concat]

private lemma tree_existsUnique_parent (hT : T.IsTree) (r₀ : V) {v : V} (hv : v ≠ r₀) :
    ∃! u : V, T.Adj u v ∧ T.dist r₀ u + 1 = T.dist r₀ v := by
  classical
  let pv : T.Path r₀ v := (hT.connected r₀ v).some.toPath
  have hnotnil : ¬ pv.val.Nil := Walk.not_nil_of_ne hv.symm
  let u₀ : V := pv.val.penultimate
  have hadj₀ : T.Adj u₀ v := pv.val.adj_penultimate hnotnil
  have hmem₀ : u₀ ∈ pv.val.support := Walk.getVert_mem_support pv.val _
  have hdist₀ : T.dist r₀ u₀ + 1 = T.dist r₀ v := by
    let pu₀ : T.Path r₀ u₀ := (hT.connected r₀ u₀).some.toPath
    have hcat := hT.isAcyclic.path_concat pu₀.property pv.property hadj₀ hmem₀
    rw [← tree_path_length_eq_dist hT pu₀, ← tree_path_length_eq_dist hT pv, hcat,
      Walk.length_concat]
  refine ⟨u₀, ⟨hadj₀, hdist₀⟩, ?_⟩
  rintro u ⟨hadj, hdist⟩
  let pu : T.Path r₀ u := (hT.connected r₀ u).some.toPath
  have hmem : u ∈ pv.val.support := by
    by_contra hnot
    have hvmem : v ∈ pu.val.support :=
      hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath pu.property pv.property hadj hnot
    have hcat := hT.isAcyclic.path_concat pv.property pu.property hadj.symm hvmem
    have hdu : T.dist r₀ u = T.dist r₀ v + 1 := by
      rw [← tree_path_length_eq_dist hT pu, ← tree_path_length_eq_dist hT pv, hcat,
        Walk.length_concat]
    omega
  exact hT.isAcyclic.eq_penultimate_of_adj_end pv.property hadj.symm hmem

private lemma tree_level_finite (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite)
    (r₀ : V) : ∀ d : ℕ, {v : V | T.dist r₀ v = d}.Finite := by
  intro d
  induction d with
  | zero =>
    have heq : {v : V | T.dist r₀ v = 0} = {r₀} := by
      ext v
      simp [hT.connected.dist_eq_zero_iff, eq_comm]
    rw [heq]
    exact Set.finite_singleton r₀
  | succ d ih =>
    have hsub : {v : V | T.dist r₀ v = d + 1} ⊆
        ⋃ u ∈ {u : V | T.dist r₀ u = d}, T.neighborSet u := by
      intro v hv
      have hvne : v ≠ r₀ := by intro h; subst h; simp at hv
      obtain ⟨u, ⟨hadj, hdu⟩, -⟩ := tree_existsUnique_parent hT r₀ hvne
      refine Set.mem_biUnion (x := u) ?_ hadj
      change T.dist r₀ u = d
      have : T.dist r₀ v = d + 1 := hv
      omega
    exact (ih.biUnion fun u _ ↦ hlf u).subset hsub

private lemma tree_sublevel_finite (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite)
    (r₀ : V) (N : ℕ) : {v : V | T.dist r₀ v ≤ N}.Finite := by
  have hsub : {v : V | T.dist r₀ v ≤ N} ⊆ ⋃ d ∈ Set.Iic N, {v : V | T.dist r₀ v = d} :=
    fun _ hv ↦ Set.mem_biUnion hv rfl
  exact ((Set.finite_Iic N).biUnion fun d _ ↦ tree_level_finite hT hlf r₀ d).subset hsub

/-! ### Polar-wedge assignment by recursion on depth -/

private def treeChildren (T : SimpleGraph V) (r₀ u : V) : Set V :=
  {v : V | T.Adj u v ∧ T.dist r₀ v = T.dist r₀ u + 1}

private lemma treeChildren_finite (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ u : V) :
    (treeChildren T r₀ u).Finite :=
  (hlf u).subset fun _ hv ↦ hv.1

private noncomputable def childCard (T : SimpleGraph V) (r₀ u : V) : ℕ :=
  Nat.card (treeChildren T r₀ u)

private noncomputable def childEquiv (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ u : V) :
    treeChildren T r₀ u ≃ Fin (childCard T r₀ u) := by
  have : Finite (treeChildren T r₀ u) := (treeChildren_finite hlf r₀ u).to_subtype
  exact Finite.equivFin (treeChildren T r₀ u)

private noncomputable def wedgeAt (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ : V) :
    ℕ → V → ℝ × ℝ
  | 0, _ => (0, Real.pi)
  | d + 1, v =>
    let _ := Classical.propDecidable
    if h : ∃ u : V, T.Adj u v ∧ T.dist r₀ u + 1 = T.dist r₀ v then
      let u := h.choose
      let p := wedgeAt hlf r₀ d u
      let k : ℕ := childCard T r₀ u
      let j : ℕ := (childEquiv hlf r₀ u ⟨v, ⟨h.choose_spec.1, h.choose_spec.2.symm⟩⟩).val
      (p.1 + (j : ℝ) * (p.2 - p.1) / (k : ℝ), p.1 + ((j : ℝ) + 1) * (p.2 - p.1) / (k : ℝ))
    else (0, Real.pi)

private noncomputable def wedgeLeft (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ v : V) : ℝ :=
  (wedgeAt hlf r₀ (T.dist r₀ v) v).1

private noncomputable def wedgeRight (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ v : V) : ℝ :=
  (wedgeAt hlf r₀ (T.dist r₀ v) v).2

private noncomputable def wedgeAngle (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ v : V) : ℝ :=
  (wedgeLeft hlf r₀ v + wedgeRight hlf r₀ v) / 2

private lemma wedge_child_eq (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ : V)
    {u v : V} (huv : T.Adj u v) (hd : T.dist r₀ v = T.dist r₀ u + 1) :
    wedgeLeft hlf r₀ v =
      wedgeLeft hlf r₀ u +
        ((childEquiv hlf r₀ u ⟨v, ⟨huv, hd⟩⟩).val : ℝ) *
          (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ) ∧
    wedgeRight hlf r₀ v =
      wedgeLeft hlf r₀ u +
        (((childEquiv hlf r₀ u ⟨v, ⟨huv, hd⟩⟩).val : ℝ) + 1) *
          (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ) := by
  have hvne : v ≠ r₀ := by intro h; subst h; simp at hd
  have hex : ∃ w : V, T.Adj w v ∧ T.dist r₀ w + 1 = T.dist r₀ v := ⟨u, huv, hd.symm⟩
  have hchoose : hex.choose = u := by
    obtain ⟨u₀, -, huniq⟩ := tree_existsUnique_parent hT r₀ hvne
    exact (huniq hex.choose hex.choose_spec).trans (huniq u ⟨huv, hd.symm⟩).symm
  have hstep : wedgeAt hlf r₀ (T.dist r₀ v) v = wedgeAt hlf r₀ (T.dist r₀ u + 1) v := by
    exact congrArg (fun n ↦ wedgeAt hlf r₀ n v) hd
  have hpair :
      wedgeAt hlf r₀ (T.dist r₀ v) v =
        (wedgeLeft hlf r₀ u +
            ((childEquiv hlf r₀ u ⟨v, ⟨huv, hd⟩⟩).val : ℝ) *
              (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ),
         wedgeLeft hlf r₀ u +
            (((childEquiv hlf r₀ u ⟨v, ⟨huv, hd⟩⟩).val : ℝ) + 1) *
              (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ)) := by
    rw [hstep]
    simp only [wedgeAt, hex, ↓reduceDIte]
    have hcast :
        (childEquiv hlf r₀ hex.choose ⟨v, ⟨hex.choose_spec.1, hex.choose_spec.2.symm⟩⟩).val =
          (childEquiv hlf r₀ u ⟨v, ⟨huv, hd⟩⟩).val := by
      cases hchoose
      rfl
    rw [hcast, hchoose]
    rfl
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

private lemma wedge_child_sub (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ : V)
    {u v : V} (huv : T.Adj u v) (hd : T.dist r₀ v = T.dist r₀ u + 1)
    (hlt_u : wedgeLeft hlf r₀ u < wedgeRight hlf r₀ u) :
    wedgeLeft hlf r₀ u ≤ wedgeLeft hlf r₀ v ∧
      wedgeLeft hlf r₀ v < wedgeRight hlf r₀ v ∧
      wedgeRight hlf r₀ v ≤ wedgeRight hlf r₀ u := by
  obtain ⟨ha, hb⟩ := wedge_child_eq hT hlf r₀ huv hd
  set j : Fin (childCard T r₀ u) := childEquiv hlf r₀ u ⟨v, ⟨huv, hd⟩⟩
  have hjlt : j.val < childCard T r₀ u := j.isLt
  have hkpos : (0 : ℝ) < (childCard T r₀ u : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (by omega : childCard T r₀ u ≠ 0)
  have hwidth : 0 < (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ) :=
    div_pos (sub_pos.mpr hlt_u) hkpos
  have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
  have hj1 : (j.val : ℝ) + 1 ≤ (childCard T r₀ u : ℝ) := by exact_mod_cast hjlt
  refine ⟨?_, ?_, ?_⟩
  · rw [ha, mul_div_assoc]
    linarith [mul_nonneg hj0 hwidth.le]
  · rw [ha, hb]
    have hdiff :
        (wedgeLeft hlf r₀ u + ((j.val : ℝ) + 1) *
            (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ)) -
          (wedgeLeft hlf r₀ u + (j.val : ℝ) *
            (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ)) =
          (wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ) := by
      ring
    linarith
  · rw [hb, mul_div_assoc]
    have hmul := mul_le_mul_of_nonneg_right hj1 hwidth.le
    have hcancel : (childCard T r₀ u : ℝ) *
        ((wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u) / (childCard T r₀ u : ℝ)) =
        wedgeRight hlf r₀ u - wedgeLeft hlf r₀ u :=
      mul_div_cancel₀ _ hkpos.ne'
    linarith

private lemma wedge_invariants (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ : V) :
    ∀ d : ℕ,
      (∀ v : V, T.dist r₀ v = d →
        0 ≤ wedgeLeft hlf r₀ v ∧
          wedgeLeft hlf r₀ v < wedgeRight hlf r₀ v ∧
          wedgeRight hlf r₀ v ≤ Real.pi) ∧
      (∀ v₁ v₂ : V, T.dist r₀ v₁ = d → T.dist r₀ v₂ = d → v₁ ≠ v₂ →
        wedgeRight hlf r₀ v₁ ≤ wedgeLeft hlf r₀ v₂ ∨
          wedgeRight hlf r₀ v₂ ≤ wedgeLeft hlf r₀ v₁) := by
  intro d
  induction d with
  | zero =>
    refine ⟨fun v hv ↦ ?_, fun v₁ v₂ hv₁ hv₂ hne ↦ ?_⟩
    · simp only [wedgeLeft, wedgeRight, hv, wedgeAt]
      exact ⟨le_rfl, Real.pi_pos, le_rfl⟩
    · have h1 : v₁ = r₀ := (hT.connected.dist_eq_zero_iff.mp hv₁).symm
      have h2 : v₂ = r₀ := (hT.connected.dist_eq_zero_iff.mp hv₂).symm
      exact absurd (h1.trans h2.symm) hne
  | succ d ih =>
    refine ⟨fun v hv ↦ ?_, fun v₁ v₂ hv₁ hv₂ hne ↦ ?_⟩
    · have hvne : v ≠ r₀ := by intro h; subst h; simp at hv
      obtain ⟨u, ⟨hadj, hdu⟩, -⟩ := tree_existsUnique_parent hT r₀ hvne
      have hdu' : T.dist r₀ u = d := by omega
      obtain ⟨h0u, hltu, hpiu⟩ := ih.1 u hdu'
      obtain ⟨hau, hlt, hbu⟩ := wedge_child_sub hT hlf r₀ hadj hdu.symm hltu
      exact ⟨h0u.trans hau, hlt, hbu.trans hpiu⟩
    · have hv₁ne : v₁ ≠ r₀ := by intro h; subst h; simp at hv₁
      have hv₂ne : v₂ ≠ r₀ := by intro h; subst h; simp at hv₂
      obtain ⟨u₁, ⟨hadj₁, hdu₁⟩, -⟩ := tree_existsUnique_parent hT r₀ hv₁ne
      obtain ⟨u₂, ⟨hadj₂, hdu₂⟩, -⟩ := tree_existsUnique_parent hT r₀ hv₂ne
      have hdu₁' : T.dist r₀ u₁ = d := by omega
      have hdu₂' : T.dist r₀ u₂ = d := by omega
      obtain ⟨ha₁, -, hb₁⟩ := wedge_child_sub hT hlf r₀ hadj₁ hdu₁.symm (ih.1 u₁ hdu₁').2.1
      obtain ⟨ha₂, -, hb₂⟩ := wedge_child_sub hT hlf r₀ hadj₂ hdu₂.symm (ih.1 u₂ hdu₂').2.1
      by_cases hu : u₁ = u₂
      · subst hu
        obtain ⟨ha₁', hb₁'⟩ := wedge_child_eq hT hlf r₀ hadj₁ hdu₁.symm
        obtain ⟨ha₂', hb₂'⟩ := wedge_child_eq hT hlf r₀ hadj₂ hdu₂.symm
        set j₁ : Fin (childCard T r₀ u₁) := childEquiv hlf r₀ u₁ ⟨v₁, ⟨hadj₁, hdu₁.symm⟩⟩
        set j₂ : Fin (childCard T r₀ u₁) := childEquiv hlf r₀ u₁ ⟨v₂, ⟨hadj₂, hdu₂.symm⟩⟩
        have hjne : j₁.val ≠ j₂.val := fun heq ↦ hne <| congrArg Subtype.val <|
          (childEquiv hlf r₀ u₁).injective (Fin.ext heq)
        have hkpos : (0 : ℝ) < (childCard T r₀ u₁ : ℝ) := by
          have := j₁.isLt
          exact_mod_cast Nat.pos_of_ne_zero (by omega : childCard T r₀ u₁ ≠ 0)
        have hwidth : 0 ≤ (wedgeRight hlf r₀ u₁ - wedgeLeft hlf r₀ u₁) /
            (childCard T r₀ u₁ : ℝ) := (div_pos (sub_pos.mpr (ih.1 u₁ hdu₁').2.1) hkpos).le
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · left
          rw [hb₁', ha₂', mul_div_assoc, mul_div_assoc]
          have hle : (j₁.val : ℝ) + 1 ≤ (j₂.val : ℝ) := by exact_mod_cast hlt
          linarith [mul_le_mul_of_nonneg_right hle hwidth]
        · right
          rw [hb₂', ha₁', mul_div_assoc, mul_div_assoc]
          have hle : (j₂.val : ℝ) + 1 ≤ (j₁.val : ℝ) := by exact_mod_cast hgt
          linarith [mul_le_mul_of_nonneg_right hle hwidth]
      · rcases ih.2 u₁ u₂ hdu₁' hdu₂' hu with hle | hle
        · exact Or.inl (hb₁.trans (hle.trans ha₂))
        · exact Or.inr (hb₂.trans (hle.trans ha₁))

private lemma wedge_bounds (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ v : V) :
    0 ≤ wedgeLeft hlf r₀ v ∧
      wedgeLeft hlf r₀ v < wedgeAngle hlf r₀ v ∧
      wedgeAngle hlf r₀ v < wedgeRight hlf r₀ v ∧
      wedgeRight hlf r₀ v ≤ Real.pi := by
  obtain ⟨h0, hlt, hpi⟩ := (wedge_invariants hT hlf r₀ (T.dist r₀ v)).1 v rfl
  refine ⟨h0, ?_, ?_, hpi⟩ <;> dsimp [wedgeAngle] <;> linarith

private lemma wedgeAngle_ne_of_same_dist (hT : T.IsTree)
    (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ : V) {u v : V}
    (hd : T.dist r₀ u = T.dist r₀ v) (hne : u ≠ v) :
    wedgeAngle hlf r₀ u ≠ wedgeAngle hlf r₀ v := by
  obtain ⟨-, hu1, hu2, -⟩ := wedge_bounds hT hlf r₀ u
  obtain ⟨-, hv1, hv2, -⟩ := wedge_bounds hT hlf r₀ v
  rcases (wedge_invariants hT hlf r₀ (T.dist r₀ u)).2 u v rfl hd.symm hne with hle | hle <;>
    linarith

/-! ### Polar-wedge drawing construction and verification -/

private noncomputable def treePos (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ v : V) : ℂ :=
  polarPt (T.dist r₀ v : ℝ) (wedgeAngle hlf r₀ v)

private noncomputable def treeArc (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite)
    (r₀ : V) ⦃u v : V⦄ (huv : T.Adj u v) :
    _root_.Path (treePos hlf r₀ u) (treePos hlf r₀ v) :=
  if hv : T.dist r₀ v = T.dist r₀ u + 1 then
    (polarPath (T.dist r₀ u) (wedgeAngle hlf r₀ u) (wedgeAngle hlf r₀ v)).cast rfl
      (by simp [treePos, hv])
  else
    have hu : T.dist r₀ u = T.dist r₀ v + 1 := (tree_adj_dist hT r₀ huv).resolve_left hv
    ((polarPath (T.dist r₀ v) (wedgeAngle hlf r₀ v) (wedgeAngle hlf r₀ u)).cast rfl
      (by simp [treePos, hu])).symm

private lemma treeArc_apply_of_child (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite)
    (r₀ : V) {u v : V} (huv : T.Adj u v) (hv : T.dist r₀ v = T.dist r₀ u + 1)
    (t : unitInterval) :
    treeArc hT hlf r₀ huv t =
      polarPath (T.dist r₀ u) (wedgeAngle hlf r₀ u) (wedgeAngle hlf r₀ v) t := by
  simp only [treeArc, hv, ↓reduceDIte]
  rfl

private lemma treeArc_apply_of_parent (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite)
    (r₀ : V) {u v : V} (huv : T.Adj u v) (hu : T.dist r₀ u = T.dist r₀ v + 1)
    (t : unitInterval) :
    treeArc hT hlf r₀ huv t =
      polarPath (T.dist r₀ v) (wedgeAngle hlf r₀ v) (wedgeAngle hlf r₀ u)
        (unitInterval.symm t) := by
  have hv : T.dist r₀ v ≠ T.dist r₀ u + 1 := by omega
  simp only [treeArc, hv, ↓reduceDIte]
  rfl

private lemma treeArc_mem_image_Ioo_exists_child (hT : T.IsTree)
    (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ : V) {u v : V} (huv : T.Adj u v)
    {z : ℂ} (hz : z ∈ treeArc hT hlf r₀ huv '' Set.Ioo (0 : unitInterval) 1) :
    ∃ (p c : V), T.Adj p c ∧ T.dist r₀ c = T.dist r₀ p + 1 ∧
      ∃ t : unitInterval, t ∈ Set.Ioo (0 : unitInterval) 1 ∧ s(u, v) = s(p, c) ∧
        z = polarPath (T.dist r₀ p) (wedgeAngle hlf r₀ p) (wedgeAngle hlf r₀ c) t := by
  rcases hz with ⟨t, ht, rfl⟩
  rcases tree_adj_dist hT r₀ huv with hv | hu
  · exact ⟨u, v, huv, hv, t, ht, rfl, treeArc_apply_of_child hT hlf r₀ huv hv t⟩
  · refine ⟨v, u, huv.symm, hu, unitInterval.symm t, ?_, Sym2.eq_swap,
      treeArc_apply_of_parent hT hlf r₀ huv hu t⟩
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    exact ⟨show (0 : ℝ) < 1 - (t : ℝ) by linarith, show (1 - (t : ℝ)) < 1 by linarith⟩

private lemma treePos_injective (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite)
    (r₀ : V) : Injective (treePos hlf r₀) := by
  intro u v h
  have hd_real : (T.dist r₀ u : ℝ) = (T.dist r₀ v : ℝ) := by
    have hn := congrArg norm h
    rwa [treePos, treePos, norm_polarPt (Nat.cast_nonneg _), norm_polarPt (Nat.cast_nonneg _)] at hn
  have hd : T.dist r₀ u = T.dist r₀ v := Nat.cast_injective hd_real
  by_cases h0 : T.dist r₀ u = 0
  · have hu : u = r₀ := (hT.connected.dist_eq_zero_iff.mp h0).symm
    have hv : v = r₀ := (hT.connected.dist_eq_zero_iff.mp (hd.symm.trans h0)).symm
    exact hu.trans hv.symm
  · have hrpos : (0 : ℝ) < (T.dist r₀ u : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    obtain ⟨h0u, hu1, hu2, hpiu⟩ := wedge_bounds hT hlf r₀ u
    obtain ⟨h0v, hv1, hv2, hpiv⟩ := wedge_bounds hT hlf r₀ v
    have hθ : wedgeAngle hlf r₀ u = wedgeAngle hlf r₀ v :=
      ((polarPt_eq_iff hrpos (Nat.cast_nonneg _)
        ⟨h0u.trans hu1.le, hu2.le.trans hpiu⟩ ⟨h0v.trans hv1.le, hv2.le.trans hpiv⟩).mp h).2
    by_contra hne
    exact wedgeAngle_ne_of_same_dist hT hlf r₀ hd hne hθ

private lemma treeArc_disjoint_Ioo (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite)
    (r₀ : V) {u₁ v₁ u₂ v₂ : V} (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    Disjoint (treeArc hT hlf r₀ h₁ '' Set.Ioo (0 : unitInterval) 1)
      (treeArc hT hlf r₀ h₂ '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  obtain ⟨p₁, c₁, hpc₁, hd₁, t₁, ht₁, he₁, rfl⟩ :=
    treeArc_mem_image_Ioo_exists_child hT hlf r₀ h₁ hz₁
  obtain ⟨p₂, c₂, hpc₂, hd₂, t₂, ht₂, he₂, heq⟩ :=
    treeArc_mem_image_Ioo_exists_child hT hlf r₀ h₂ hz₂
  have hne' : s(p₁, c₁) ≠ s(p₂, c₂) := by rwa [← he₁, ← he₂]
  have ht₁0 : (0 : ℝ) < (t₁ : ℝ) := ht₁.1
  have ht₁1 : (t₁ : ℝ) < 1 := ht₁.2
  have ht₂0 : (0 : ℝ) < (t₂ : ℝ) := ht₂.1
  have ht₂1 : (t₂ : ℝ) < 1 := ht₂.2
  obtain ⟨h0₁, hp1₁, hp2₁, hpi₁⟩ := wedge_bounds hT hlf r₀ p₁
  obtain ⟨h0₂, hp1₂, hp2₂, hpi₂⟩ := wedge_bounds hT hlf r₀ p₂
  have hφ₁_mem : (1 - (t₁ : ℝ)) * wedgeAngle hlf r₀ p₁ + (t₁ : ℝ) * wedgeAngle hlf r₀ c₁ ∈
      Set.Ioo (wedgeLeft hlf r₀ p₁) (wedgeRight hlf r₀ p₁) := by
    obtain ⟨-, hc1, hc2, -⟩ := wedge_bounds hT hlf r₀ c₁
    obtain ⟨hsub1, -, hsub2⟩ := wedge_child_sub hT hlf r₀ hpc₁ hd₁ (hp1₁.trans hp2₁)
    constructor <;> nlinarith
  have hφ₂_mem : (1 - (t₂ : ℝ)) * wedgeAngle hlf r₀ p₂ + (t₂ : ℝ) * wedgeAngle hlf r₀ c₂ ∈
      Set.Ioo (wedgeLeft hlf r₀ p₂) (wedgeRight hlf r₀ p₂) := by
    obtain ⟨-, hc1, hc2, -⟩ := wedge_bounds hT hlf r₀ c₂
    obtain ⟨hsub1, -, hsub2⟩ := wedge_child_sub hT hlf r₀ hpc₂ hd₂ (hp1₂.trans hp2₂)
    constructor <;> nlinarith
  have hr₁pos : 0 < (T.dist r₀ p₁ : ℝ) + (t₁ : ℝ) := by positivity
  have hr₂nonneg : 0 ≤ (T.dist r₀ p₂ : ℝ) + (t₂ : ℝ) := by positivity
  obtain ⟨hr_eq, hφ_eq⟩ := (polarPt_eq_iff hr₁pos hr₂nonneg
    ⟨h0₁.trans hφ₁_mem.1.le, hφ₁_mem.2.le.trans hpi₁⟩
    ⟨h0₂.trans hφ₂_mem.1.le, hφ₂_mem.2.le.trans hpi₂⟩).mp heq
  have hdp : T.dist r₀ p₁ = T.dist r₀ p₂ := by
    have hn1 : T.dist r₀ p₁ < T.dist r₀ p₂ + 1 := by
      exact_mod_cast (by linarith : (T.dist r₀ p₁ : ℝ) < (T.dist r₀ p₂ : ℝ) + 1)
    have hn2 : T.dist r₀ p₂ < T.dist r₀ p₁ + 1 := by
      exact_mod_cast (by linarith : (T.dist r₀ p₂ : ℝ) < (T.dist r₀ p₁ : ℝ) + 1)
    omega
  have ht_eq : (t₁ : ℝ) = (t₂ : ℝ) := by rw [hdp] at hr_eq; linarith
  by_cases hp : p₁ = p₂
  · subst hp
    have hcne : c₁ ≠ c₂ := fun h ↦ hne' (by rw [h])
    rw [← ht_eq] at hφ_eq
    have hθ_eq : wedgeAngle hlf r₀ c₁ = wedgeAngle hlf r₀ c₂ := by
      have hmul : (t₁ : ℝ) * (wedgeAngle hlf r₀ c₁ - wedgeAngle hlf r₀ c₂) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ht₁0.ne')
    exact wedgeAngle_ne_of_same_dist hT hlf r₀ (hd₁.trans hd₂.symm) hcne hθ_eq
  · rcases (wedge_invariants hT hlf r₀ (T.dist r₀ p₁)).2 p₁ p₂ rfl hdp.symm hp with hle | hle <;>
      linarith [hφ₁_mem.1, hφ₁_mem.2, hφ₂_mem.1, hφ₂_mem.2]

private lemma tree_isLocallyFinitePlanarDrawing (hT : T.IsTree)
    (hlf : ∀ v : V, (T.neighborSet v).Finite) (r₀ : V) :
    T.IsLocallyFinitePlanarDrawing (treePos hlf r₀) (treeArc hT hlf r₀) := by
  rw [isLocallyFinitePlanarDrawing_iff, isPlanarDrawing_iff]
  refine ⟨⟨treePos_injective hT hlf r₀, ?_, ?_, ?_, fun u₁ v₁ u₂ v₂ h₁ h₂ hne ↦
      treeArc_disjoint_Ioo hT hlf r₀ h₁ h₂ hne⟩, ?_⟩
  · intro u v huv
    rcases tree_adj_dist hT r₀ huv with hv | hu
    · intro t₁ t₂ h
      rw [treeArc_apply_of_child hT hlf r₀ huv hv, treeArc_apply_of_child hT hlf r₀ huv hv] at h
      exact polarPath_injective _ _ _ h
    · intro t₁ t₂ h
      rw [treeArc_apply_of_parent hT hlf r₀ huv hu, treeArc_apply_of_parent hT hlf r₀ huv hu] at h
      simpa using congrArg unitInterval.symm (polarPath_injective _ _ _ h)
  · intro u v huv
    ext z
    rcases tree_adj_dist hT r₀ huv with hv | hu
    · refine ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩⟩
      · rw [treeArc_apply_of_child hT hlf r₀ huv hv,
          ← treeArc_apply_of_parent hT hlf r₀ huv.symm hv, ht]
      · rw [treeArc_apply_of_parent hT hlf r₀ huv.symm hv, unitInterval.symm_symm,
          ← treeArc_apply_of_child hT hlf r₀ huv hv, ht]
    · refine ⟨fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨unitInterval.symm t, ?_⟩⟩
      · rw [treeArc_apply_of_parent hT hlf r₀ huv hu, unitInterval.symm_symm,
          ← treeArc_apply_of_child hT hlf r₀ huv.symm hu, ht]
      · rw [treeArc_apply_of_child hT hlf r₀ huv.symm hu,
          ← treeArc_apply_of_parent hT hlf r₀ huv hu, ht]
  · intro u v huv w hw
    obtain ⟨p, c, -, -, t, ht, -, heq⟩ := treeArc_mem_image_Ioo_exists_child hT hlf r₀ huv hw
    have hn := congrArg norm heq
    rw [treePos, norm_polarPt (Nat.cast_nonneg _), norm_polarPath] at hn
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hlt1 : T.dist r₀ p < T.dist r₀ w := by
      exact_mod_cast (by linarith : (T.dist r₀ p : ℝ) < (T.dist r₀ w : ℝ))
    have hlt2 : T.dist r₀ w < T.dist r₀ p + 1 := by
      exact_mod_cast (by linarith : (T.dist r₀ w : ℝ) < (T.dist r₀ p : ℝ) + 1)
    omega
  · intro z
    let N : ℕ := Nat.ceil (‖z‖ + 1)
    have hceil : ‖z‖ + 1 ≤ (N : ℝ) := Nat.le_ceil _
    refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_, ?_⟩
    · refine (tree_sublevel_finite hT hlf r₀ N).subset fun v hv ↦ ?_
      have hdist : ‖treePos hlf r₀ v - z‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hv
      have htri : ‖treePos hlf r₀ v‖ ≤ ‖treePos hlf r₀ v - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (treePos hlf r₀ v - z) z
      have hnorm : ‖treePos hlf r₀ v‖ = (T.dist r₀ v : ℝ) := norm_polarPt (Nat.cast_nonneg _)
      exact_mod_cast (by linarith : (T.dist r₀ v : ℝ) ≤ (N : ℝ))
    · let S : Set V := {x : V | T.dist r₀ x ≤ N + 1}
      have hSfin : S.Finite := tree_sublevel_finite hT hlf r₀ (N + 1)
      refine ((hSfin.prod hSfin).image (fun p : V × V ↦ s(p.1, p.2))).subset ?_
      rintro e ⟨u, v, huv, rfl, w, hw_ball, t, rfl⟩
      have hdist : ‖treeArc hT hlf r₀ huv t - z‖ < 1 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
      have htri : ‖treeArc hT hlf r₀ huv t‖ ≤ ‖treeArc hT hlf r₀ huv t - z‖ + ‖z‖ := by
        simpa [sub_add_cancel] using norm_add_le (treeArc hT hlf r₀ huv t - z) z
      have hboth : T.dist r₀ u ≤ N + 1 ∧ T.dist r₀ v ≤ N + 1 := by
        rcases tree_adj_dist hT r₀ huv with hv | hu
        · have hnorm : ‖treeArc hT hlf r₀ huv t‖ = (T.dist r₀ u : ℝ) + (t : ℝ) := by
            rw [treeArc_apply_of_child hT hlf r₀ huv hv, norm_polarPath]
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
          have hnat : T.dist r₀ u ≤ N := by
            exact_mod_cast (by linarith : (T.dist r₀ u : ℝ) ≤ (N : ℝ))
          omega
        · have hnorm :
              ‖treeArc hT hlf r₀ huv t‖ = (T.dist r₀ v : ℝ) + (unitInterval.symm t : ℝ) := by
            rw [treeArc_apply_of_parent hT hlf r₀ huv hu, norm_polarPath]
          have ht0 : (0 : ℝ) ≤ (unitInterval.symm t : ℝ) := (unitInterval.symm t).property.1
          have hnat : T.dist r₀ v ≤ N := by
            exact_mod_cast (by linarith : (T.dist r₀ v : ℝ) ≤ (N : ℝ))
          omega
      exact ⟨(u, v), hboth, rfl⟩

end RootedTree

/-! ### Main planarity theorems for locally finite trees -/

/-- Every locally finite tree admits a locally finite topological planar drawing in `ℂ`. -/
theorem IsTree.isLocallyFinitePlanar {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite) :
    T.IsLocallyFinitePlanar := by
  obtain ⟨r₀⟩ := hT.connected.nonempty
  rw [isLocallyFinitePlanar_iff]
  exact ⟨treePos hlf r₀, treeArc hT hlf r₀, tree_isLocallyFinitePlanarDrawing hT hlf r₀⟩

/-- Every locally finite tree is topologically planar in `ℂ`. -/
theorem IsTree.isTopologicallyPlanar {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite) :
    T.IsTopologicallyPlanar :=
  (hT.isLocallyFinitePlanar hlf).isTopologicallyPlanar

/-- Every locally finite tree is Kuratowski-planar (excludes `K₅` and `K₃,₃` as topological
minors). -/
theorem IsTree.isKuratowskiPlanar {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (hlf : ∀ v : V, (T.neighborSet v).Finite) :
    T.IsKuratowskiPlanar :=
  (hT.isTopologicallyPlanar hlf).isKuratowskiPlanar

/-! ### Concrete infinite witness: the infinite rooted binary tree on `List Bool` -/

/-- The infinite rooted binary tree on `List Bool`, where two binary words are adjacent if one is
obtained from the other by prepending a single Boolean bit. -/
def binaryTreeGraph : SimpleGraph (List Bool) where
  Adj u v := (∃ b : Bool, u = b :: v) ∨ (∃ b : Bool, v = b :: u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact absurd (congrArg List.length hb) (by simp)
    · exact absurd (congrArg List.length hb) (by simp)⟩

/-- Definitional expansion of `SimpleGraph.binaryTreeGraph`. -/
theorem binaryTreeGraph_def :
    binaryTreeGraph =
      { Adj := fun u v ↦ (∃ b : Bool, u = b :: v) ∨ (∃ b : Bool, v = b :: u)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun _ h ↦ by
          rcases h with ⟨b, hb⟩ | ⟨b, hb⟩
          · exact absurd (congrArg List.length hb) (by simp)
          · exact absurd (congrArg List.length hb) (by simp)⟩ } := by
  rfl

/-- Adjacency characterization for `SimpleGraph.binaryTreeGraph`. -/
@[simp, grind =]
theorem binaryTreeGraph_adj (u v : List Bool) :
    binaryTreeGraph.Adj u v ↔ (∃ b : Bool, u = b :: v) ∨ (∃ b : Bool, v = b :: u) :=
  Iff.rfl

private lemma binaryTreeGraph_reachable_nil (u : List Bool) :
    binaryTreeGraph.Reachable u [] := by
  induction u with
  | nil => exact Reachable.refl []
  | cons b l ih => exact (Adj.reachable (Or.inl ⟨b, rfl⟩)).trans ih

private lemma binaryTreeGraph_eq_tail_of_length_le {w x : List Bool}
    (hadj : binaryTreeGraph.Adj w x) (hlen : x.length ≤ w.length) :
    x = w.tail := by
  rcases hadj with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [hb]; rfl
  · have h : x.length = w.length + 1 := by simp [hb]
    omega

/-- The infinite rooted binary tree `binaryTreeGraph` on `List Bool` is a tree. -/
theorem binaryTreeGraph_isTree : binaryTreeGraph.IsTree := by
  refine ⟨⟨fun u v ↦ (binaryTreeGraph_reachable_nil u).trans
      (binaryTreeGraph_reachable_nil v).symm⟩, ?_⟩
  intro v c hc
  obtain ⟨w, hw_mem, hw_max⟩ :=
    c.support.toFinset.exists_max_image List.length ⟨v, by simp⟩
  have hw : w ∈ c.support := List.mem_toFinset.mp hw_mem
  let c' := c.rotate w hw
  have hc' : c'.IsCycle := hc.rotate hw
  have hsnd_mem : c'.snd ∈ c.support :=
    (Walk.mem_support_rotate_iff c w hw).mp (Walk.getVert_mem_support c' 1)
  have hpen_mem : c'.penultimate ∈ c.support :=
    (Walk.mem_support_rotate_iff c w hw).mp (Walk.getVert_mem_support c' _)
  have hsnd_eq : c'.snd = w.tail :=
    binaryTreeGraph_eq_tail_of_length_le (c'.adj_snd hc'.not_nil)
      (hw_max _ (List.mem_toFinset.mpr hsnd_mem))
  have hpen_eq : c'.penultimate = w.tail :=
    binaryTreeGraph_eq_tail_of_length_le (c'.adj_penultimate hc'.not_nil).symm
      (hw_max _ (List.mem_toFinset.mpr hpen_mem))
  exact hc'.snd_ne_penultimate (hsnd_eq.trans hpen_eq.symm)

/-- Every vertex of `binaryTreeGraph` has finitely many (at most three) neighbors. -/
theorem binaryTreeGraph_neighborSet_finite (v : List Bool) :
    (binaryTreeGraph.neighborSet v).Finite := by
  refine (({true :: v, false :: v, v.tail} : Set (List Bool)).toFinite).subset fun w hw ↦ ?_
  rcases hw with ⟨b, hb⟩ | ⟨b, hb⟩
  · rw [hb]
    simp
  · cases b <;> simp [hb]

/-- Concrete infinite witness: the infinite rooted binary tree `binaryTreeGraph` on `List Bool`
admits a locally finite topological planar drawing in `ℂ`. -/
theorem binaryTreeGraph_isLocallyFinitePlanar : binaryTreeGraph.IsLocallyFinitePlanar :=
  binaryTreeGraph_isTree.isLocallyFinitePlanar binaryTreeGraph_neighborSet_finite

/-- Concrete infinite witness: the infinite rooted binary tree `binaryTreeGraph` on `List Bool` is
topologically planar in `ℂ`. -/
theorem binaryTreeGraph_isTopologicallyPlanar : binaryTreeGraph.IsTopologicallyPlanar :=
  binaryTreeGraph_isTree.isTopologicallyPlanar binaryTreeGraph_neighborSet_finite

/-- Concrete infinite witness: the infinite rooted binary tree `binaryTreeGraph` on `List Bool` is
Kuratowski-planar. -/
theorem binaryTreeGraph_isKuratowskiPlanar : binaryTreeGraph.IsKuratowskiPlanar :=
  binaryTreeGraph_isTree.isKuratowskiPlanar binaryTreeGraph_neighborSet_finite

end SimpleGraph
