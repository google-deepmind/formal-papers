module

public import Mathlib.Algebra.Order.Group.Action.End
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Primitive

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index

/-!
# $s$-Arc-Transitive Simple Graphs, Normal Quotients, and Bi-Quasiprimitive Actions

Foundational definitions, counting identities, and structural API for $s$-arc-transitive simple
graphs, bi-quasiprimitive group actions, and normal quotient graphs $\Gamma_N$.

## Main declarations

- $s$-arcs & transitivity: `SimpleGraph.IsSArc`, `SimpleGraph.SArc` (`truncate`, `reverse`,
  `shift`, `snoc`), `SimpleGraph.Iso.mapSArc`, `SimpleGraph.IsGroupSArcTransitive`,
  `SimpleGraph.IsSArcTransitive`, `SimpleGraph.Iso.autCongr`,
  `SimpleGraph.natCard_sArc_eq_of_isRegularOfDegree`,
  `SimpleGraph.natCard_stabilizer_vert_eq_mul_stabilizer_sArc`,
  `SimpleGraph.natCard_stabilizer_vert_eq_of_sArc_semiregular`,
  `SimpleGraph.natCard_stabilizer_vert_eq_three_mul_two_pow`.
- Bi-quasiprimitive actions & normal quotients: `MulAction.IsBiQuasiprimitive`,
  `MulAction.IsBiQuasiprimitiveAction`,
  `MulAction.not_isBiQuasiprimitiveAction_of_isQuasiPreprimitive`,
  `MulAction.not_isBiQuasiprimitive_of_isQuasiPreprimitive`,
  `MulAction.isBiQuasiprimitiveAction_multiplicative_zmod_four`,
  `MulAction.isBiQuasiprimitive_multiplicative_zmod_four`,
  `MulAction.not_isBiQuasiprimitiveAction_multiplicative_zmod_three`,
  `MulAction.not_isBiQuasiprimitive_multiplicative_zmod_three`, `SimpleGraph.normalQuotient`,
  `SimpleGraph.normalQuotientActionKer`, `SimpleGraph.normalQuotientAutHom`,
  `SimpleGraph.normalQuotientAutSubgroup`, `SimpleGraph.normalQuotientAutSubgroupMulEquiv`,
  `SimpleGraph.normalQuotientLocallyFinite`.

## References

* Sho Kubota, Kiyoto Yoshino, *Arc search in graphs via Szegedy walks*, arXiv:2604.19134 (2026)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. $s$-Arcs, Automorphism Actions, $(G, s)$-Arc-Transitivity, and Counting -/

namespace SimpleGraph

variable {V W : Type*}

/-- A tuple $\gamma : \mathrm{Fin}(s + 1) \to V$ is an $s$-arc in $\Gamma$ if consecutive vertices
are adjacent and no two-step segment backtracks ($\gamma_i \ne \gamma_j$ for $i + 2 = j$). -/
@[expose]
def IsSArc (Γ : SimpleGraph V) (s : ℕ) (γ : Fin (s + 1) → V) : Prop :=
  (∀ i : Fin s, Γ.Adj (γ i.castSucc) (γ i.succ)) ∧
    ∀ i j : Fin (s + 1), (i : ℕ) + 2 = (j : ℕ) → γ i ≠ γ j

/-- Characterization unfolding `SimpleGraph.IsSArc`. -/
lemma isSArc_iff {Γ : SimpleGraph V} {s : ℕ} {γ : Fin (s + 1) → V} :
    Γ.IsSArc s γ ↔ (∀ i : Fin s, Γ.Adj (γ i.castSucc) (γ i.succ)) ∧
      ∀ i j : Fin (s + 1), (i : ℕ) + 2 = (j : ℕ) → γ i ≠ γ j := Iff.rfl

/-- The bundled type of $s$-arcs $(v_0, v_1, \dots, v_s)$ in a simple graph $\Gamma$. -/
@[expose]
def SArc (Γ : SimpleGraph V) (s : ℕ) : Type _ := {γ : Fin (s + 1) → V // Γ.IsSArc s γ}

/-- Coercion of an $s$-arc to its underlying vertex tuple $\mathrm{Fin}(s + 1) \to V$. -/
instance instFunLikeSArc (Γ : SimpleGraph V) (s : ℕ) : FunLike (Γ.SArc s) (Fin (s + 1)) V :=
  ⟨Subtype.val, fun _ _ h ↦ Subtype.ext h⟩

/-- Finiteness of the type of $s$-arcs in a simple graph on a finite vertex type. -/
instance instFiniteSArc [Finite V] (Γ : SimpleGraph V) (s : ℕ) : Finite (Γ.SArc s) :=
  Subtype.finite

variable {Γ : SimpleGraph V} {Γ' : SimpleGraph W}

/-- Extensionality for bundled $s$-arcs via their vertex functions. -/
@[ext]
lemma SArc.ext {s : ℕ} {γ₁ γ₂ : Γ.SArc s} (h : ∀ i : Fin (s + 1), γ₁ i = γ₂ i) : γ₁ = γ₂ :=
  DFunLike.ext γ₁ γ₂ h

/-- Construct a bundled $s$-arc from a vertex tuple and an `IsSArc` proof. -/
@[expose]
def SArc.mk {s : ℕ} (γ : Fin (s + 1) → V) (hγ : Γ.IsSArc s γ) : Γ.SArc s := ⟨γ, hγ⟩

/-- Evaluation of `SArc.mk γ hγ` at index `i`. -/
@[simp, grind =]
lemma SArc.mk_apply {s : ℕ} (γ : Fin (s + 1) → V) (hγ : Γ.IsSArc s γ) (i : Fin (s + 1)) :
    SArc.mk γ hγ i = γ i := rfl

/-- Consecutive vertices along an $s$-arc are adjacent in $\Gamma$. -/
lemma SArc.adj_castSucc_succ {s : ℕ} (γ : Γ.SArc s) (i : Fin s) :
    Γ.Adj (γ i.castSucc) (γ i.succ) := γ.property.1 i

/-- Vertices at distance two along an $s$-arc are distinct. -/
lemma SArc.ne_of_val_add_two_eq {s : ℕ} (γ : Γ.SArc s) {i j : Fin (s + 1)}
    (hij : (i : ℕ) + 2 = (j : ℕ)) : γ i ≠ γ j := γ.property.2 i j hij

/-- Truncation of an $s$-arc to its initial $s'$-arc for $s' \le s$. -/
@[expose]
def SArc.truncate {s' s : ℕ} (hle : s' ≤ s) (γ : Γ.SArc s) : Γ.SArc s' :=
  ⟨fun i ↦ γ (i.castLE (Nat.add_le_add_right hle 1)),
    ⟨fun i ↦ γ.adj_castSucc_succ (i.castLE hle), fun _ _ hij ↦ γ.ne_of_val_add_two_eq hij⟩⟩

/-- Vertex formula for `SArc.truncate`. -/
@[simp, grind =]
lemma SArc.truncate_apply {s' s : ℕ} (hle : s' ≤ s) (γ : Γ.SArc s) (i : Fin (s' + 1)) :
    γ.truncate hle i = γ (i.castLE (Nat.add_le_add_right hle 1)) := rfl

/-- Reversal $(v_s, v_{s - 1}, \dots, v_0)$ of an $s$-arc $(v_0, v_1, \dots, v_s)$. -/
@[expose]
def SArc.reverse {s : ℕ} (γ : Γ.SArc s) : Γ.SArc s :=
  ⟨fun i ↦ γ i.rev, ⟨fun i ↦ by
      have h1 : i.rev.succ = i.castSucc.rev := by ext; simp [Fin.val_rev]; omega
      have h2 : i.rev.castSucc = i.succ.rev := by ext; simp [Fin.val_rev]
      have hadj := (γ.adj_castSucc_succ i.rev).symm; rwa [h1, h2] at hadj,
    fun i j hij ↦ (γ.ne_of_val_add_two_eq (i := j.rev) (j := i.rev)
      (by simp only [Fin.val_rev]; omega)).symm⟩⟩

/-- Vertex formula for `SArc.reverse`. -/
@[simp, grind =]
lemma SArc.reverse_apply {s : ℕ} (γ : Γ.SArc s) (i : Fin (s + 1)) : γ.reverse i = γ i.rev := rfl

/-- Reversing an $s$-arc twice yields the original $s$-arc. -/
@[simp, grind =]
lemma SArc.reverse_reverse {s : ℕ} (γ : Γ.SArc s) : γ.reverse.reverse = γ :=
  SArc.ext fun i ↦ by simp only [reverse_apply, Fin.rev_rev]

/-- Tail shift $(v_1, \dots, v_{s + 1})$ of an $(s + 1)$-arc $(v_0, v_1, \dots, v_{s + 1})$. -/
@[expose]
def SArc.shift {s : ℕ} (γ : Γ.SArc (s + 1)) : Γ.SArc s :=
  ⟨fun i ↦ γ i.succ, ⟨fun i ↦ by simpa only [Fin.succ_castSucc] using γ.adj_castSucc_succ i.succ,
    fun i j hij ↦ γ.ne_of_val_add_two_eq (i := i.succ) (j := j.succ)
      (by simp only [Fin.val_succ]; omega)⟩⟩

/-- Vertex formula for `SArc.shift`. -/
@[simp, grind =]
lemma SArc.shift_apply {s : ℕ} (γ : Γ.SArc (s + 1)) (i : Fin (s + 1)) : γ.shift i = γ i.succ := rfl

/-- Append a non-backtracking neighbor $w$ to an $s$-arc $\gamma$ to form an $(s + 1)$-arc. -/
def SArc.snoc {s : ℕ} (γ : Γ.SArc s) (w : V) (hadj : Γ.Adj (γ (Fin.last s)) w)
    (hne : ∀ i : Fin (s + 1), (i : ℕ) + 1 = s → γ i ≠ w) : Γ.SArc (s + 1) :=
  SArc.mk (fun i ↦ if h : (i : ℕ) < s + 1 then γ ⟨i, h⟩ else w) <| isSArc_iff.mpr ⟨fun i ↦ by
      simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
      by_cases his : (i.succ : ℕ) < s + 1
      · simp only [his, ↓reduceDIte]
        exact γ.adj_castSucc_succ ⟨i, by simp only [Fin.val_succ] at his; omega⟩
      · simp only [his, ↓reduceDIte]
        rwa [show (⟨i, i.isLt⟩ : Fin (s + 1)) = Fin.last s from
          Fin.ext (by simp only [Fin.val_last]; simp only [Fin.val_succ] at his; omega)],
    fun i j hij ↦ by
      have hi : (i : ℕ) < s + 1 := by omega
      simp only [hi, ↓reduceDIte]
      by_cases hj : (j : ℕ) < s + 1
      · simp only [hj, ↓reduceDIte]; exact γ.ne_of_val_add_two_eq hij
      · simp only [hj, ↓reduceDIte]; exact hne ⟨i, hi⟩ (by dsimp only; omega)⟩

/-- Initial `s + 1` vertices of `SArc.snoc γ w ...` agree with `γ`. -/
@[simp, grind =]
lemma SArc.snoc_castSucc {s : ℕ} (γ : Γ.SArc s) (w : V) (hadj : Γ.Adj (γ (Fin.last s)) w)
    (hne : ∀ i : Fin (s + 1), (i : ℕ) + 1 = s → γ i ≠ w) (i : Fin (s + 1)) :
    SArc.snoc γ w hadj hne i.castSucc = γ i := by
  simp only [snoc, mk_apply, Fin.val_castSucc, i.isLt, ↓reduceDIte, Fin.eta]

/-- Terminal vertex of `SArc.snoc γ w ...` equals `w`. -/
@[simp, grind =]
lemma SArc.snoc_last {s : ℕ} (γ : Γ.SArc s) (w : V) (hadj : Γ.Adj (γ (Fin.last s)) w)
    (hne : ∀ i : Fin (s + 1), (i : ℕ) + 1 = s → γ i ≠ w) :
    SArc.snoc γ w hadj hne (Fin.last (s + 1)) = w := by
  simp only [snoc, mk_apply, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- Truncating `SArc.snoc γ w ...` to length `s` recovers `γ`. -/
@[simp]
lemma SArc.truncate_snoc {s : ℕ} (γ : Γ.SArc s) (w : V) (hadj : Γ.Adj (γ (Fin.last s)) w)
    (hne : ∀ i : Fin (s + 1), (i : ℕ) + 1 = s → γ i ≠ w) :
    (SArc.snoc γ w hadj hne).truncate (Nat.le_succ s) = γ :=
  SArc.ext fun i ↦ SArc.snoc_castSucc γ w hadj hne i

/-- Bijection on $s$-arcs induced by a graph isomorphism $\varphi : \Gamma \simeq_g \Gamma'$. -/
@[expose]
def Iso.mapSArc (φ : Γ ≃g Γ') (s : ℕ) : Γ.SArc s ≃ Γ'.SArc s where
  toFun γ := ⟨fun i ↦ φ (γ i), ⟨fun i ↦ φ.map_rel_iff.mpr (γ.adj_castSucc_succ i),
    fun _ _ hij ↦ φ.injective.ne (γ.ne_of_val_add_two_eq hij)⟩⟩
  invFun γ := ⟨fun i ↦ φ.symm (γ i), ⟨fun i ↦ φ.symm.map_rel_iff.mpr (γ.adj_castSucc_succ i),
    fun _ _ hij ↦ φ.symm.injective.ne (γ.ne_of_val_add_two_eq hij)⟩⟩
  left_inv γ := SArc.ext fun i ↦ φ.symm_apply_apply (γ i)
  right_inv γ := SArc.ext fun i ↦ φ.apply_symm_apply (γ i)

/-- Evaluation of `φ.mapSArc s γ` at index `i`. -/
@[simp, grind =]
lemma Iso.mapSArc_apply (φ : Γ ≃g Γ') (s : ℕ) (γ : Γ.SArc s) (i : Fin (s + 1)) :
    φ.mapSArc s γ i = φ (γ i) := rfl

/-- Evaluation of `(φ.mapSArc s).symm γ` at index `i`. -/
@[simp, grind =]
lemma Iso.mapSArc_symm_apply (φ : Γ ≃g Γ') (s : ℕ) (γ : Γ'.SArc s) (i : Fin (s + 1)) :
    (φ.mapSArc s).symm γ i = φ.symm (γ i) := rfl

/-- Induced action of the graph automorphism group $\Gamma \simeq_g \Gamma$ on $s$-arcs. -/
instance instMulActionIsoSArc (Γ : SimpleGraph V) (s : ℕ) : MulAction (Γ ≃g Γ) (Γ.SArc s) where
  smul φ γ := φ.mapSArc s γ
  one_smul _ := SArc.ext fun _ ↦ rfl
  mul_smul _ _ _ := SArc.ext fun _ ↦ rfl

/-- Pointwise formula for the automorphism group action on an $s$-arc. -/
@[simp, grind =]
lemma iso_smul_sArc_apply {s : ℕ} (φ : Γ ≃g Γ) (γ : Γ.SArc s) (i : Fin (s + 1)) :
    (φ • γ) i = φ (γ i) := rfl

/-- Pointwise formula for a subgroup action on an $s$-arc. -/
@[simp, grind =]
lemma subgroup_smul_sArc_apply {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (g : G) (γ : Γ.SArc s)
    (i : Fin (s + 1)) : (g • γ) i = g.val (γ i) := rfl

/-- Equivariance of `SArc.truncate` under the subgroup action. -/
@[simp]
lemma SArc.truncate_smul {G : Subgroup (Γ ≃g Γ)} {s' s : ℕ} (hle : s' ≤ s) (g : G)
    (γ : Γ.SArc s) : (g • γ).truncate hle = g • γ.truncate hle := rfl

/-- Equivariance of `SArc.reverse` under the subgroup action. -/
@[simp]
lemma SArc.reverse_smul {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (g : G) (γ : Γ.SArc s) :
    (g • γ).reverse = g • γ.reverse := rfl

/-- Equivariance of `SArc.shift` under the subgroup action. -/
@[simp]
lemma SArc.shift_smul {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (g : G) (γ : Γ.SArc (s + 1)) :
    (g • γ).shift = g • γ.shift := rfl

/-- Every subgroup $H \le (\Gamma \simeq_g \Gamma)$ acts faithfully on $V$. -/
instance instFaithfulSMulSubgroupIso (Γ : SimpleGraph V) (H : Subgroup (Γ ≃g Γ)) :
    FaithfulSMul H V := ⟨fun h ↦ Subtype.ext (RelIso.ext h)⟩

/-- $\Gamma$ is $(G, s)$-arc-transitive if $s \ge 1$, $\Gamma$ has an $s$-arc, and
$G \le (\Gamma \simeq_g \Gamma)$ acts pretransitively on $V$ and on $\Gamma.\mathrm{SArc}\, s$. -/
@[expose]
def IsGroupSArcTransitive (Γ : SimpleGraph V) (G : Subgroup (Γ ≃g Γ)) (s : ℕ) : Prop :=
  1 ≤ s ∧ Nonempty (Γ.SArc s) ∧ MulAction.IsPretransitive G V ∧
    MulAction.IsPretransitive G (Γ.SArc s)

/-- Characterization unfolding `SimpleGraph.IsGroupSArcTransitive`. -/
lemma isGroupSArcTransitive_iff {G : Subgroup (Γ ≃g Γ)} {s : ℕ} :
    Γ.IsGroupSArcTransitive G s ↔ 1 ≤ s ∧ Nonempty (Γ.SArc s) ∧
      MulAction.IsPretransitive G V ∧ MulAction.IsPretransitive G (Γ.SArc s) := Iff.rfl

/-- $\Gamma$ is $s$-arc-transitive if it is $(\mathrm{Aut}(\Gamma), s)$-arc-transitive. -/
@[expose]
def IsSArcTransitive (Γ : SimpleGraph V) (s : ℕ) : Prop := Γ.IsGroupSArcTransitive ⊤ s

/-- Characterization unfolding `SimpleGraph.IsSArcTransitive`. -/
lemma isSArcTransitive_iff {s : ℕ} : Γ.IsSArcTransitive s ↔ Γ.IsGroupSArcTransitive ⊤ s := Iff.rfl

/-- Upward subgroup monotonicity of $(G, s)$-arc-transitivity for $G \le H$. -/
theorem IsGroupSArcTransitive.mono_subgroup {G H : Subgroup (Γ ≃g Γ)} {s : ℕ}
    (hGH : G ≤ H) (h : Γ.IsGroupSArcTransitive G s) : Γ.IsGroupSArcTransitive H s :=
  ⟨h.1, h.2.1, ⟨fun u v ↦ let ⟨g, hg⟩ := h.2.2.1.exists_smul_eq u v; ⟨⟨g.val, hGH g.property⟩, hg⟩⟩,
    ⟨fun γ₁ γ₂ ↦ let ⟨g, hg⟩ := h.2.2.2.exists_smul_eq γ₁ γ₂; ⟨⟨g.val, hGH g.property⟩, hg⟩⟩⟩

/-- Every $(G, s)$-arc-transitive simple graph is $s$-arc-transitive. -/
theorem IsGroupSArcTransitive.isSArcTransitive {G : Subgroup (Γ ≃g Γ)} {s : ℕ}
    (h : Γ.IsGroupSArcTransitive G s) : Γ.IsSArcTransitive s := h.mono_subgroup le_top

/-- Conjugation isomorphism $(\Gamma \simeq_g \Gamma) \simeq^* (\Gamma' \simeq_g \Gamma')$. -/
@[expose]
def Iso.autCongr (e : Γ ≃g Γ') : (Γ ≃g Γ) ≃* (Γ' ≃g Γ') where
  toFun φ := (e.symm.trans φ).trans e
  invFun ψ := (e.trans ψ).trans e.symm
  left_inv _ := RelIso.ext fun _ ↦ by simp only [RelIso.trans_apply, RelIso.symm_apply_apply]
  right_inv _ := RelIso.ext fun _ ↦ by simp only [RelIso.trans_apply, RelIso.apply_symm_apply]
  map_mul' _ _ := RelIso.ext fun _ ↦ by
    simp only [RelIso.coe_mul, Function.comp_apply, RelIso.trans_apply, RelIso.symm_apply_apply]

/-- Evaluation of `e.autCongr φ` on a vertex `w`. -/
@[simp, grind =]
lemma Iso.autCongr_apply (e : Γ ≃g Γ') (φ : Γ ≃g Γ) (w : W) :
    e.autCongr φ w = e (φ (e.symm w)) := rfl

/-- Pushforward of $(G, s)$-arc-transitivity along $e : \Gamma \simeq_g \Gamma'$. -/
theorem Iso.isGroupSArcTransitive_map (e : Γ ≃g Γ') {G : Subgroup (Γ ≃g Γ)} {s : ℕ}
    (h : Γ.IsGroupSArcTransitive G s) :
    Γ'.IsGroupSArcTransitive (G.map e.autCongr.toMonoidHom) s := by
  refine ⟨h.1, h.2.1.map (e.mapSArc s), ⟨fun u v ↦ ?_⟩, ⟨fun γ₁ γ₂ ↦ ?_⟩⟩
  · obtain ⟨g, hgv⟩ := h.2.2.1.exists_smul_eq (e.symm u) (e.symm v)
    exact ⟨⟨e.autCongr.toMonoidHom g.val, g.val, g.property, rfl⟩,
      (congrArg e hgv).trans (e.apply_symm_apply v)⟩
  · obtain ⟨g, hgγ⟩ := h.2.2.2.exists_smul_eq ((e.mapSArc s).symm γ₁) ((e.mapSArc s).symm γ₂)
    exact ⟨⟨e.autCongr.toMonoidHom g.val, g.val, g.property, rfl⟩, SArc.ext fun i ↦
      (congrArg e (DFunLike.congr_fun hgγ i)).trans (e.apply_symm_apply (γ₂ i))⟩

/-- Graph-isomorphism invariance of $(G, s)$-arc-transitivity along `Iso.autCongr`. -/
theorem Iso.isGroupSArcTransitive_map_iff (e : Γ ≃g Γ') (G : Subgroup (Γ ≃g Γ)) (s : ℕ) :
    Γ'.IsGroupSArcTransitive (G.map e.autCongr.toMonoidHom) s ↔
      Γ.IsGroupSArcTransitive G s := by
  refine ⟨fun h ↦ ?_, e.isGroupSArcTransitive_map⟩
  have h' := e.symm.isGroupSArcTransitive_map h
  have hc : e.symm.autCongr.toMonoidHom.comp e.autCongr.toMonoidHom = MonoidHom.id _ := by
    ext φ v; simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, autCongr_apply,
      RelIso.symm_symm, RelIso.symm_apply_apply, MonoidHom.id_apply]
  rwa [Subgroup.map_map, hc, Subgroup.map_id] at h'

/-- Graph-isomorphism invariance of $s$-arc-transitivity. -/
theorem Iso.isSArcTransitive_iff (e : Γ ≃g Γ') (s : ℕ) :
    Γ.IsSArcTransitive s ↔ Γ'.IsSArcTransitive s := by
  rw [Γ.isSArcTransitive_iff, Γ'.isSArcTransitive_iff, ← e.isGroupSArcTransitive_map_iff ⊤ s,
    Subgroup.map_top_of_surjective _ e.autCongr.surjective]

/-- In any $(G, s)$-arc-transitive graph ($s \ge 2$), every vertex has at least two neighbors. -/
theorem IsGroupSArcTransitive.exists_two_adj {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (hs : 2 ≤ s)
    (h : Γ.IsGroupSArcTransitive G s) (v : V) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ Γ.Adj v w₁ ∧ Γ.Adj v w₂ := by
  obtain ⟨γ⟩ := h.2.1; let i0 : Fin s := ⟨0, by omega⟩; let i1 : Fin s := ⟨1, by omega⟩
  obtain ⟨g, rfl⟩ := h.2.2.1.exists_smul_eq (γ i1.castSucc) v
  exact ⟨g.val (γ i0.castSucc), g.val (γ i1.succ), g.val.injective.ne (γ.ne_of_val_add_two_eq rfl),
    g.val.map_rel_iff.mpr (γ.adj_castSucc_succ i0).symm,
      g.val.map_rel_iff.mpr (γ.adj_castSucc_succ i1)⟩

private lemma exists_truncate_eq_of_exists_two_adj
    (hdeg : ∀ v : V, ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ Γ.Adj v w₁ ∧ Γ.Adj v w₂) :
    ∀ {s' s : ℕ} (hle : s' ≤ s) (γ' : Γ.SArc s'), ∃ γ : Γ.SArc s, γ.truncate hle = γ' := by
  intro s' s hle γ'; induction s, hle using Nat.le_induction with
  | base => exact ⟨γ', SArc.ext fun _ ↦ rfl⟩
  | succ k hsk ih =>
    obtain ⟨γk, hγk⟩ := ih; obtain ⟨w₁, w₂, hwne, hw₁, hw₂⟩ := hdeg (γk (Fin.last k))
    obtain ⟨w, hwadj, hprev_ne⟩ :
        ∃ w, Γ.Adj (γk (Fin.last k)) w ∧ ∀ i : Fin (k + 1), (i : ℕ) + 1 = k → γk i ≠ w := by
      by_cases hw : ∃ i : Fin (k + 1), (i : ℕ) + 1 = k ∧ γk i = w₁
      · obtain ⟨i₀, hi₀, rfl⟩ := hw
        exact ⟨w₂, hw₂, fun i hi ↦ by obtain rfl : i = i₀ := Fin.ext (by omega); exact hwne⟩
      · exact ⟨w₁, hw₁, fun i hi hEq ↦ hw ⟨i, hi, hEq⟩⟩
    exact ⟨SArc.snoc γk w hwadj hprev_ne, hγk ▸ SArc.ext fun i ↦
      SArc.snoc_castSucc γk w hwadj hprev_ne (i.castLE (Nat.add_le_add_right hsk 1))⟩

/-- Downward monotonicity of $(G, s)$-arc-transitivity for $1 \le s' \le s$. -/
theorem IsGroupSArcTransitive.mono {G : Subgroup (Γ ≃g Γ)} {s' s : ℕ}
    (hs' : 1 ≤ s') (hle : s' ≤ s) (h : Γ.IsGroupSArcTransitive G s) :
    Γ.IsGroupSArcTransitive G s' := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact h
  · obtain ⟨γ₀⟩ := h.2.1; refine ⟨hs', ⟨γ₀.truncate hle⟩, h.2.2.1, ⟨fun γ₁' γ₂' ↦ ?_⟩⟩
    obtain ⟨γ₁, rfl⟩ := exists_truncate_eq_of_exists_two_adj (h.exists_two_adj (by omega)) hle γ₁'
    obtain ⟨γ₂, rfl⟩ := exists_truncate_eq_of_exists_two_adj (h.exists_two_adj (by omega)) hle γ₂'
    obtain ⟨g, rfl⟩ := h.2.2.2.exists_smul_eq γ₁ γ₂
    exact ⟨g, (SArc.truncate_smul hle g γ₁).symm⟩

/-- Downward monotonicity of $s$-arc-transitivity for $1 \le s' \le s$. -/
theorem IsSArcTransitive.mono {s' s : ℕ} (hs' : 1 ≤ s') (hle : s' ≤ s)
    (h : Γ.IsSArcTransitive s) : Γ.IsSArcTransitive s' := IsGroupSArcTransitive.mono hs' hle h

private def sArcOneEquivSigmaNeighborSet (Γ : SimpleGraph V) :
    Γ.SArc 1 ≃ Σ v : V, Γ.neighborSet v :=
  ⟨fun γ ↦ ⟨γ 0, ⟨γ 1, γ.adj_castSucc_succ 0⟩⟩,
   fun p ↦ SArc.mk (fun i ↦ if (i : ℕ) = 0 then p.1 else p.2.val)
     ⟨fun i ↦ match i with | ⟨0, _⟩ => p.2.property, fun _ _ hij ↦ by omega⟩,
   fun _ ↦ SArc.ext fun i ↦ match i with | 0 => rfl | 1 => rfl, fun _ ↦ rfl⟩

private def sArcSuccEquivSigmaSubtypeNe (Γ : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) :
    Γ.SArc (k + 1) ≃
      Σ γ : Γ.SArc k, {w : V // Γ.Adj (γ (Fin.last k)) w ∧ γ ⟨k - 1, by omega⟩ ≠ w} where
  toFun γ := ⟨γ.truncate (Nat.le_succ k), ⟨γ (Fin.last (k + 1)), γ.adj_castSucc_succ (Fin.last k),
    γ.ne_of_val_add_two_eq
      (i := (⟨k - 1, by omega⟩ : Fin (k + 1)).castLE (Nat.add_le_add_right (Nat.le_succ k) 1))
      (j := Fin.last (k + 1)) (by simp only [Fin.val_castLE, Fin.val_last]; omega)⟩⟩
  invFun p := SArc.snoc p.1 p.2.val p.2.property.1 fun i hi ↦ by
    rw [show i = ⟨k - 1, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact p.2.property.2
  left_inv _ := SArc.ext fun i ↦
    Fin.lastCases (SArc.snoc_last _ _ _ _) (fun j ↦ SArc.snoc_castSucc _ _ _ _ j) i
  right_inv := fun ⟨_, _, _⟩ ↦ Sigma.ext (SArc.truncate_snoc _ _ _ _)
    ((Subtype.heq_iff_coe_eq (fun _ ↦ by simp only [SArc.truncate_snoc])).mpr (by
      simp only [SArc.snoc_last]))

private lemma natCard_nonbacktracking_ext [Γ.LocallyFinite] {d : ℕ}
    (hreg : Γ.IsRegularOfDegree d) {u v : V} (hadj : Γ.Adj v u) :
    Nat.card {w : V // Γ.Adj u w ∧ v ≠ w} = d - 1 := by
  classical
  let e : {w : V // Γ.Adj u w ∧ v ≠ w} ≃ ↑((Γ.neighborFinset u).erase v) :=
    Equiv.subtypeEquivRight fun _ ↦ by
      simp only [Finset.mem_erase, Γ.mem_neighborFinset, ne_comm, and_comm]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_erase_of_mem ((Γ.mem_neighborFinset u v).mpr hadj.symm),
    Γ.card_neighborFinset_eq_degree, hreg u]

/-- Counting $s$-arcs in a finite $d$-regular graph ($s \ge 1$):
$|\Gamma.\mathrm{SArc}\, s| = |V| \cdot d (d - 1)^{s - 1}$. -/
theorem natCard_sArc_eq_of_isRegularOfDegree [Finite V] [Γ.LocallyFinite] {d s : ℕ}
    (hs : 1 ≤ s) (hreg : Γ.IsRegularOfDegree d) :
    Nat.card (Γ.SArc s) = Nat.card V * (d * (d - 1) ^ (s - 1)) := by
  cases nonempty_fintype V; induction s, hs using Nat.le_induction with
  | base =>
    rw [Nat.card_congr (sArcOneEquivSigmaNeighborSet Γ), Nat.card_sigma]
    have hdeg : ∀ v : V, Nat.card (Γ.neighborSet v) = d := fun v ↦ by
      rw [Nat.card_eq_fintype_card, Γ.card_neighborSet_eq_degree, hreg v]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
      Nat.sub_self, pow_zero, mul_one]
  | succ k hk ih =>
    have : Fintype (Γ.SArc k) := Fintype.ofFinite (Γ.SArc k)
    rw [Nat.card_congr (sArcSuccEquivSigmaSubtypeNe Γ hk), Nat.card_sigma]
    have hstep : ∀ γ : Γ.SArc k,
        Nat.card {w : V // Γ.Adj (γ (Fin.last k)) w ∧ γ ⟨k - 1, by omega⟩ ≠ w} = d - 1 := fun γ ↦ by
      have hadj := γ.adj_castSucc_succ ⟨k - 1, by omega⟩
      rw [show (⟨k - 1, by omega⟩ : Fin k).succ = Fin.last k from by ext; simp; omega] at hadj
      exact natCard_nonbacktracking_ext hreg hadj
    simp only [hstep, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, rfl⟩
    rw [ih, Nat.add_sub_cancel, Nat.succ_sub_one, pow_succ]; simp only [Nat.mul_assoc]

private lemma natCard_group_eq_natCard_mul_stabilizer {G α : Type*} [Group G] [MulAction G α]
    [MulAction.IsPretransitive G α] (a : α) :
    Nat.card G = Nat.card α * Nat.card (MulAction.stabilizer G a) := by
  rw [← MulAction.index_stabilizer_of_transitive (G := G) (x := a)]
  exact Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G a)

/-- Orbit-stabilizer identity for $(G, s)$-arc-transitive $d$-regular graphs:
$|G_v| = d (d - 1)^{s - 1} |G_\gamma|$. -/
theorem natCard_stabilizer_vert_eq_mul_stabilizer_sArc [Finite V] [Γ.LocallyFinite]
    {G : Subgroup (Γ ≃g Γ)} {d s : ℕ} (hreg : Γ.IsRegularOfDegree d)
    (hG : Γ.IsGroupSArcTransitive G s) (v : V) (γ : Γ.SArc s) :
    Nat.card (MulAction.stabilizer G v) =
      d * (d - 1) ^ (s - 1) * Nat.card (MulAction.stabilizer G γ) := by
  have : Nonempty V := ⟨γ 0⟩; have := hG.2.2.1; have := hG.2.2.2
  have h1 := natCard_group_eq_natCard_mul_stabilizer (G := G) v
  have h2 := natCard_group_eq_natCard_mul_stabilizer (G := G) γ
  rw [natCard_sArc_eq_of_isRegularOfDegree hG.1 hreg, mul_assoc] at h2
  exact Nat.mul_left_cancel Nat.card_pos (h1.symm.trans h2)

/-- Orbit-stabilizer formula under semiregularity on $s$-arcs: $|G_v| = d (d - 1)^{s - 1}$. -/
theorem natCard_stabilizer_vert_eq_of_sArc_semiregular [Finite V] [Γ.LocallyFinite]
    {G : Subgroup (Γ ≃g Γ)} {d s : ℕ} (hreg : Γ.IsRegularOfDegree d)
    (hG : Γ.IsGroupSArcTransitive G s)
    (hsemi : ∀ (g : G) (γ : Γ.SArc s), g • γ = γ → g = 1) (v : V) :
    Nat.card (MulAction.stabilizer G v) = d * (d - 1) ^ (s - 1) := by
  obtain ⟨γ⟩ := hG.2.1
  have hbot : MulAction.stabilizer G γ = ⊥ :=
    eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (hsemi g γ hg)
  rw [natCard_stabilizer_vert_eq_mul_stabilizer_sArc hreg hG v γ, hbot, Nat.card_unique, mul_one]

/-- Cubic ($d = 3$) corollary of `natCard_stabilizer_vert_eq_of_sArc_semiregular`:
$|G_v| = 3 \cdot 2^{s - 1}$. -/
theorem natCard_stabilizer_vert_eq_three_mul_two_pow [Finite V] [Γ.LocallyFinite]
    {G : Subgroup (Γ ≃g Γ)} {s : ℕ} (hreg : Γ.IsRegularOfDegree 3)
    (hG : Γ.IsGroupSArcTransitive G s)
    (hsemi : ∀ (g : G) (γ : Γ.SArc s), g • γ = γ → g = 1) (v : V) :
    Nat.card (MulAction.stabilizer G v) = 3 * 2 ^ (s - 1) :=
  natCard_stabilizer_vert_eq_of_sArc_semiregular hreg hG hsemi v

end SimpleGraph

/-! ### 2. Normal Quotient Graphs and Bi-Quasiprimitive Actions -/

namespace MulAction

/-- Induced left action of $G$ on $\alpha / N$ for $N \trianglelefteq G$:
$g \cdot (N a) = N (g \cdot a)$. -/
instance instMulActionOrbitRelQuotientNormal {G α : Type*} [Group G] [MulAction G α]
    (N : Subgroup G) [hN : N.Normal] : MulAction G (orbitRel.Quotient N α) where
  smul g := Quotient.map' (fun a ↦ g • a) fun _ b ⟨n, hnb⟩ ↦ by
    subst hnb; refine ⟨⟨g * n * g⁻¹, hN.conj_mem n n.property g⟩, ?_⟩
    have hc : (n : G) • b = n • b := rfl
    simp only [Subgroup.mk_smul, mul_smul, inv_smul_smul, hc]
  one_smul q := Quotient.inductionOn q fun a ↦ congrArg Quotient.mk'' (one_smul G a)
  mul_smul g₁ g₂ q := Quotient.inductionOn q fun a ↦ congrArg Quotient.mk'' (mul_smul g₁ g₂ a)

end MulAction

/-- Evaluation of the induced $G$-action on $N$-orbit cosets. -/
@[simp]
lemma smul_orbitRelQuotient_mk {G α : Type*} [Group G] [MulAction G α]
    (N : Subgroup G) [N.Normal] (g : G) (a : α) :
    g • (⟦a⟧ : MulAction.orbitRel.Quotient N α) = ⟦g • a⟧ := rfl

namespace MulAction

/-- A group $G$ acts **bi-quasiprimitively** on $\alpha$ (intended for finite faithful actions)
if $G$ acts pretransitively on $\alpha$, every nontrivial normal subgroup $M \trianglelefteq G$
satisfies `Nat.card (orbitRel.Quotient M α) ≤ 2`, and at least one nontrivial normal subgroup
$M \trianglelefteq G$ has exactly two orbits on $\alpha$.

Note: on infinite types where `orbitRel.Quotient M α` may be infinite, `Nat.card` defaults to `0`,
and nontriviality is tested via `M ≠ ⊥` rather than `fixedPoints M α ≠ Set.univ`. For the general
notion without finiteness or faithfulness assumptions, see `MulAction.IsBiQuasiprimitiveAction`
(which is equivalent to `MulAction.IsBiQuasiprimitive` under `[Finite α] [FaithfulSMul G α]`). -/
@[expose]
def IsBiQuasiprimitive (G α : Type*) [Group G] [MulAction G α] : Prop :=
  IsPretransitive G α ∧
    (∀ M : Subgroup G, M.Normal → M ≠ ⊥ → Nat.card (orbitRel.Quotient M α) ≤ 2) ∧
    ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ Nat.card (orbitRel.Quotient M α) = 2

/-- Characterization unfolding `MulAction.IsBiQuasiprimitive`. -/
lemma isBiQuasiprimitive_iff (G α : Type*) [Group G] [MulAction G α] :
    IsBiQuasiprimitive G α ↔ IsPretransitive G α ∧
      (∀ M : Subgroup G, M.Normal → M ≠ ⊥ → Nat.card (orbitRel.Quotient M α) ≤ 2) ∧
      ∃ M : Subgroup G, M.Normal ∧ M ≠ ⊥ ∧ Nat.card (orbitRel.Quotient M α) = 2 := Iff.rfl

/-- General bi-quasiprimitivity of a group action (without assuming finiteness of $\alpha$ or
faithfulness of the action): $G$ acts pretransitively on $\alpha$, every normal subgroup
$M \trianglelefteq G$ acting nontrivially on $\alpha$ (`fixedPoints M α ≠ Set.univ`) has finitely
many and at most two orbits on $\alpha$, and some such normal subgroup has exactly two orbits on
$\alpha$. -/
@[expose]
def IsBiQuasiprimitiveAction (G α : Type*) [Group G] [MulAction G α] : Prop :=
  IsPretransitive G α ∧
    (∀ M : Subgroup G, M.Normal → fixedPoints M α ≠ Set.univ →
      Finite (orbitRel.Quotient M α) ∧ Nat.card (orbitRel.Quotient M α) ≤ 2) ∧
    ∃ M : Subgroup G, M.Normal ∧ fixedPoints M α ≠ Set.univ ∧
      Nat.card (orbitRel.Quotient M α) = 2

/-- For a faithful action, a subgroup $M \le G$ acts nontrivially on $\alpha$ iff $M \ne \bot$. -/
lemma fixedPoints_ne_univ_iff_ne_bot {G α : Type*} [Group G] [MulAction G α] [FaithfulSMul G α]
    (M : Subgroup G) : fixedPoints M α ≠ Set.univ ↔ M ≠ ⊥ := by
  constructor
  · intro hfix hbot
    apply hfix
    rw [Set.eq_univ_iff_forall]
    intro a m
    have hm : (m : G) = 1 := Subgroup.mem_bot.mp (hbot ▸ m.property)
    change (m : G) • a = a
    rw [hm, one_smul]
  · intro hne hfix
    apply hne
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    refine eq_of_smul_eq_smul (α := α) fun a ↦ ?_
    exact ((hfix ▸ Set.mem_univ a : a ∈ fixedPoints M α) ⟨g, hg⟩).trans (one_smul G a).symm

/-- Every faithful action satisfying `MulAction.IsBiQuasiprimitiveAction` also satisfies
`MulAction.IsBiQuasiprimitive`. -/
theorem IsBiQuasiprimitiveAction.isBiQuasiprimitive {G α : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] (h : IsBiQuasiprimitiveAction G α) : IsBiQuasiprimitive G α := by
  obtain ⟨htr, hle, M, hMN, hMfix, hcard2⟩ := h
  refine ⟨htr, fun N hNN hNne ↦ ?_, M, hMN, (fixedPoints_ne_univ_iff_ne_bot M).mp hMfix, hcard2⟩
  exact (hle N hNN ((fixedPoints_ne_univ_iff_ne_bot N).mpr hNne)).2

/-- On a finite type with a faithful action, `MulAction.IsBiQuasiprimitiveAction` and
`MulAction.IsBiQuasiprimitive` are equivalent. -/
theorem isBiQuasiprimitiveAction_iff_isBiQuasiprimitive {G α : Type*} [Group G] [MulAction G α]
    [Finite α] [FaithfulSMul G α] :
    IsBiQuasiprimitiveAction G α ↔ IsBiQuasiprimitive G α := by
  refine ⟨IsBiQuasiprimitiveAction.isBiQuasiprimitive, fun ⟨htr, hle, M, hMN, hMne, hcard2⟩ ↦ ?_⟩
  refine ⟨htr, fun N hNN hNfix ↦ ?_, M, hMN, (fixedPoints_ne_univ_iff_ne_bot M).mpr hMne, hcard2⟩
  exact ⟨inferInstance, hle N hNN ((fixedPoints_ne_univ_iff_ne_bot N).mp hNfix)⟩

/-- Mutual exclusivity of quasiprimitivity and general bi-quasiprimitivity on nonempty sets
(without requiring faithfulness or finiteness). -/
theorem not_isBiQuasiprimitiveAction_of_isQuasiPreprimitive {G α : Type*} [Group G] [MulAction G α]
    [Nonempty α] (hQ : IsQuasiPreprimitive G α) : ¬ IsBiQuasiprimitiveAction G α := by
  rintro ⟨_, _, M, hMN, hMfix, hcard2⟩
  have := hMN
  have htr : IsPretransitive M α := hQ.isPretransitive_of_normal hMfix
  have : Unique (orbitRel.Quotient M α) :=
    { default := ⟦Classical.arbitrary α⟧
      uniq := Quotient.ind fun x ↦ by
        have := htr
        obtain ⟨m, rfl⟩ := exists_smul_eq M (Classical.arbitrary α) x
        exact Quotient.sound' ⟨m, rfl⟩ }
  have h1 : Nat.card (orbitRel.Quotient M α) = 1 := Nat.card_unique
  omega

/-- Mutual exclusivity of quasiprimitivity and bi-quasiprimitivity for faithful actions on
nonempty sets. -/
theorem not_isBiQuasiprimitive_of_isQuasiPreprimitive {G α : Type*} [Group G] [MulAction G α]
    [FaithfulSMul G α] [Nonempty α] (hQ : IsQuasiPreprimitive G α) :
    ¬ IsBiQuasiprimitive G α := by
  rintro ⟨_, _, M, hMN, hMne, hcard2⟩
  have := hMN
  have htr : IsPretransitive M α :=
    hQ.isPretransitive_of_normal ((fixedPoints_ne_univ_iff_ne_bot M).mpr hMne)
  have : Unique (orbitRel.Quotient M α) :=
    { default := ⟦Classical.arbitrary α⟧
      uniq := Quotient.ind fun x ↦ by
        have := htr
        obtain ⟨m, rfl⟩ := exists_smul_eq M (Classical.arbitrary α) x
        exact Quotient.sound' ⟨m, rfl⟩ }
  have h1 : Nat.card (orbitRel.Quotient M α) = 1 := Nat.card_unique
  omega

/-- Example of a bi-quasiprimitive action in the general sense: `Multiplicative (ZMod 4)` acts
bi-quasiprimitively on `ZMod 4`. -/
theorem isBiQuasiprimitiveAction_multiplicative_zmod_four :
    IsBiQuasiprimitiveAction (Multiplicative (ZMod 4)) (ZMod 4) := by
  have : FaithfulSMul (Multiplicative (ZMod 4)) (ZMod 4) :=
    ⟨fun h ↦ Multiplicative.toAdd.injective (by
      have h0 : _ + (0 : ZMod 4) = _ + (0 : ZMod 4) := h 0; simpa only [add_zero] using h0)⟩
  have : Finite (Multiplicative (ZMod 4)) := Finite.of_equiv (ZMod 4) Multiplicative.ofAdd
  have horb : ∀ M : Subgroup (Multiplicative (ZMod 4)),
      Nat.card (orbitRel.Quotient M (ZMod 4)) * Nat.card M = 4 := fun M ↦ by
    let e : orbitRel.Quotient M (ZMod 4) ≃ Multiplicative (ZMod 4) ⧸ M :=
      { toFun := Quotient.lift (fun x : ZMod 4 ↦ QuotientGroup.mk (Multiplicative.ofAdd x))
          fun x y ⟨m, hm⟩ ↦ (QuotientGroup.eq).mpr <| by
            have hxy : Multiplicative.toAdd m.val + y = x := hm
            rw [show (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y = m.val⁻¹ from
              Multiplicative.toAdd.injective (by
                simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, ← hxy, neg_add, add_assoc,
                  neg_add_cancel, add_zero])]
            exact M.inv_mem m.property
        invFun := Quotient.lift (fun g : Multiplicative (ZMod 4) ↦ ⟦Multiplicative.toAdd g⟧)
          fun g₁ g₂ h ↦ Quotient.sound' ⟨⟨(g₁⁻¹ * g₂)⁻¹,
            M.inv_mem (QuotientGroup.leftRel_apply.mp h)⟩, by
            change Multiplicative.toAdd (g₁⁻¹ * g₂)⁻¹ + Multiplicative.toAdd g₂ =
              Multiplicative.toAdd g₁
            simp only [toAdd_inv, toAdd_mul, neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]⟩
        left_inv := Quotient.ind fun _ ↦ rfl, right_inv := Quotient.ind fun _ ↦ rfl }
    rw [Nat.card_congr e, ← Subgroup.card_eq_card_quotient_mul_card_subgroup M,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  refine ⟨⟨fun x y ↦ ⟨Multiplicative.ofAdd (y - x), sub_add_cancel y x⟩⟩, fun M _ hfix ↦ ?_, ?_⟩
  · have hne : M ≠ ⊥ := (fixedPoints_ne_univ_iff_ne_bot M).mp hfix
    obtain ⟨m, hm, hm1⟩ : ∃ m ∈ M, m ≠ 1 := by
      by_contra! hall; exact hne (eq_bot_iff.mpr fun g hg ↦ Subgroup.mem_bot.mpr (hall g hg))
    have : Finite M := Subtype.finite
    have : Nontrivial M := ⟨⟨⟨m, hm⟩, ⟨1, M.one_mem⟩, fun h ↦ hm1 (congrArg Subtype.val h)⟩⟩
    have hmul : Nat.card (orbitRel.Quotient M (ZMod 4)) * 2 ≤ 4 :=
      (Nat.mul_le_mul_left _
        (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)).trans_eq (horb M)
    exact ⟨inferInstance, by omega⟩
  · let M₀ : Subgroup (Multiplicative (ZMod 4)) :=
      { carrier := {g | Multiplicative.toAdd g = 0 ∨ Multiplicative.toAdd g = 2}
        mul_mem' := by rintro a b (ha | ha) (hb | hb) <;>
          simp only [Set.mem_ofPred_eq, toAdd_mul, ha, hb] <;> decide
        one_mem' := Or.inl rfl
        inv_mem' := by rintro a (ha | ha) <;>
          simp only [Set.mem_ofPred_eq, toAdd_inv, ha] <;> decide }
    have hmem2 : Multiplicative.ofAdd (2 : ZMod 4) ∈ M₀ := Or.inr rfl
    have hM0_ne : M₀ ≠ ⊥ := fun hbot ↦ absurd (show (2 : ZMod 4) = 0 from
      congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp (hbot ▸ hmem2))) (by decide)
    have h02 : (0 : ZMod 4) ≠ 2 := by decide
    let e0 : M₀ ≃ Fin 2 := ⟨fun g ↦ if Multiplicative.toAdd g.val = 2 then 1 else 0,
      fun b ↦ if b = 1 then ⟨Multiplicative.ofAdd 2, hmem2⟩ else ⟨1, Or.inl rfl⟩,
      fun ⟨_, hg⟩ ↦ Subtype.ext <| Multiplicative.toAdd.injective <| by
        rcases hg with h | h <;> simp [h, h02],
      fun b ↦ match b with | 0 => by simp [h02] | 1 => by simp⟩
    have h4 := horb M₀; rw [Nat.card_congr e0, Nat.card_fin] at h4
    exact ⟨M₀, inferInstance, (fixedPoints_ne_univ_iff_ne_bot M₀).mpr hM0_ne, by omega⟩

/-- Example of a bi-quasiprimitive action: `Multiplicative (ZMod 4)` acts bi-quasiprimitively on
`ZMod 4`. -/
theorem isBiQuasiprimitive_multiplicative_zmod_four :
    IsBiQuasiprimitive (Multiplicative (ZMod 4)) (ZMod 4) := by
  have : FaithfulSMul (Multiplicative (ZMod 4)) (ZMod 4) :=
    ⟨fun h ↦ Multiplicative.toAdd.injective (by
      have h0 : _ + (0 : ZMod 4) = _ + (0 : ZMod 4) := h 0; simpa only [add_zero] using h0)⟩
  exact isBiQuasiprimitiveAction_multiplicative_zmod_four.isBiQuasiprimitive

/-- Example of an action that is not bi-quasiprimitive in the general sense:
`Multiplicative (ZMod 3)` acts primitively on `ZMod 3`. -/
theorem not_isBiQuasiprimitiveAction_multiplicative_zmod_three :
    ¬ IsBiQuasiprimitiveAction (Multiplicative (ZMod 3)) (ZMod 3) := by
  have : IsPretransitive (Multiplicative (ZMod 3)) (ZMod 3) :=
    ⟨fun x y ↦ ⟨Multiplicative.ofAdd (y - x), sub_add_cancel y x⟩⟩
  have hprim : IsPreprimitive (Multiplicative (ZMod 3)) (ZMod 3) :=
    IsPreprimitive.of_prime_card (by rw [Nat.card_zmod]; exact Nat.prime_three)
  exact not_isBiQuasiprimitiveAction_of_isQuasiPreprimitive hprim.isQuasiPreprimitive

/-- Example of an action that is not bi-quasiprimitive: `Multiplicative (ZMod 3)` acts primitively
on `ZMod 3`. -/
theorem not_isBiQuasiprimitive_multiplicative_zmod_three :
    ¬ IsBiQuasiprimitive (Multiplicative (ZMod 3)) (ZMod 3) := by
  have : FaithfulSMul (Multiplicative (ZMod 3)) (ZMod 3) :=
    ⟨fun h ↦ Multiplicative.toAdd.injective (by
      have h0 : _ + (0 : ZMod 3) = _ + (0 : ZMod 3) := h 0; simpa only [add_zero] using h0)⟩
  exact fun h ↦ not_isBiQuasiprimitiveAction_multiplicative_zmod_three
    (isBiQuasiprimitiveAction_iff_isBiQuasiprimitive.mpr h)

end MulAction

namespace SimpleGraph

variable {V : Type*}

/-- The **normal quotient graph** $\Gamma_N$ on $V / N$: distinct $N$-orbits are adjacent iff
joined by an edge of $\Gamma$. -/
@[expose]
def normalQuotient (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)} (N : Subgroup G) :
    SimpleGraph (MulAction.orbitRel.Quotient N V) where
  Adj B B' := B ≠ B' ∧ ∃ u v : V, ⟦u⟧ = B ∧ ⟦v⟧ = B' ∧ Γ.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, v, hu, hv, hadj⟩ ↦ ⟨hne.symm, v, u, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable {Γ : SimpleGraph V} {G : Subgroup (Γ ≃g Γ)}

/-- Characterization of adjacency in the normal quotient graph $\Gamma_N$. -/
@[simp, grind =]
lemma normalQuotient_adj (N : Subgroup G) (B B' : MulAction.orbitRel.Quotient N V) :
    (Γ.normalQuotient N).Adj B B' ↔
      B ≠ B' ∧ ∃ u v : V, ⟦u⟧ = B ∧ ⟦v⟧ = B' ∧ Γ.Adj u v := Iff.rfl

/-- Distinct $N$-orbits connected by an edge of $\Gamma$ are adjacent in $\Gamma_N$. -/
lemma normalQuotient_adj_mk_of_adj (N : Subgroup G) {u v : V} (hadj : Γ.Adj u v)
    (hne : (⟦u⟧ : MulAction.orbitRel.Quotient N V) ≠ ⟦v⟧) :
    (Γ.normalQuotient N).Adj ⟦u⟧ ⟦v⟧ := ⟨hne, u, v, rfl, rfl, hadj⟩

/-- Kernel $K \trianglelefteq G$ of the induced permutation action of $G$ on $V / N$. -/
@[expose]
def normalQuotientActionKer (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)} (N : Subgroup G)
    [N.Normal] : Subgroup G := (MulAction.toPermHom G (MulAction.orbitRel.Quotient N V)).ker

/-- Normality of the action kernel `SimpleGraph.normalQuotientActionKer`. -/
instance instNormalNormalQuotientActionKer (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)}
    (N : Subgroup G) [N.Normal] : (Γ.normalQuotientActionKer N).Normal := MonoidHom.normal_ker _

/-- Orbit-wise membership characterization for `SimpleGraph.normalQuotientActionKer`. -/
@[simp, grind =]
lemma mem_normalQuotientActionKer_iff (N : Subgroup G) [N.Normal] {g : G} :
    g ∈ Γ.normalQuotientActionKer N ↔ ∀ B : MulAction.orbitRel.Quotient N V, g • B = B := by
  simp only [normalQuotientActionKer, MonoidHom.mem_ker, Equiv.Perm.ext_iff,
    MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one, id_eq]

/-- Vertex-wise membership characterization for `SimpleGraph.normalQuotientActionKer`. -/
lemma mem_normalQuotientActionKer_iff_forall_vert (N : Subgroup G) [N.Normal] {g : G} :
    g ∈ Γ.normalQuotientActionKer N ↔
      ∀ v : V, (⟦g • v⟧ : MulAction.orbitRel.Quotient N V) = ⟦v⟧ := by
  rw [mem_normalQuotientActionKer_iff]
  exact ⟨fun h v ↦ h ⟦v⟧, fun h B ↦ Quotient.inductionOn B h⟩

/-- The normal subgroup $N$ is contained in the action kernel $K$ on $V / N$. -/
lemma le_normalQuotientActionKer (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)}
    (N : Subgroup G) [N.Normal] : N ≤ Γ.normalQuotientActionKer N := fun g hg ↦
  (Γ.mem_normalQuotientActionKer_iff_forall_vert N).mpr fun _ ↦ Quotient.sound' ⟨⟨g, hg⟩, rfl⟩

/-- The induced action of $G$ on $V / N$ preserves adjacency in $\Gamma_N$. -/
lemma normalQuotient_adj_smul_of_adj (N : Subgroup G) [N.Normal] (g : G)
    {B B' : MulAction.orbitRel.Quotient N V} (h : (Γ.normalQuotient N).Adj B B') :
    (Γ.normalQuotient N).Adj (g • B) (g • B') := by
  obtain ⟨hne, u, v, rfl, rfl, hadj⟩ := h
  exact ⟨(MulAction.bijective g).injective.ne hne, g • u, g • v, rfl, rfl,
    g.val.map_rel_iff.mpr hadj⟩

/-- Induced homomorphism $G \to^* (\Gamma_N \simeq_g \Gamma_N)$ from the $G$-action on $V / N$. -/
@[expose]
def normalQuotientAutHom (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)} (N : Subgroup G) [N.Normal] :
    G →* (Γ.normalQuotient N ≃g Γ.normalQuotient N) where
  toFun g := { toEquiv := MulAction.toPerm g
               map_rel_iff' := ⟨fun h ↦ by
                 simpa only [MulAction.toPerm_apply, inv_smul_smul] using
                   normalQuotient_adj_smul_of_adj N g⁻¹ h, normalQuotient_adj_smul_of_adj N g⟩ }
  map_one' := RelIso.ext (one_smul G)
  map_mul' g₁ g₂ := RelIso.ext (mul_smul g₁ g₂)

/-- Action of `Γ.normalQuotientAutHom N g` on an $N$-orbit vertex of $\Gamma_N$. -/
@[simp, grind =]
lemma normalQuotientAutHom_apply (N : Subgroup G) [N.Normal] (g : G)
    (B : MulAction.orbitRel.Quotient N V) : Γ.normalQuotientAutHom N g B = g • B := rfl

/-- The kernel of `Γ.normalQuotientAutHom N` equals `Γ.normalQuotientActionKer N`. -/
@[simp]
lemma ker_normalQuotientAutHom (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)} (N : Subgroup G)
    [N.Normal] : (Γ.normalQuotientAutHom N).ker = Γ.normalQuotientActionKer N := by
  ext g; simp only [MonoidHom.mem_ker, RelIso.ext_iff, normalQuotientAutHom_apply, RelIso.coe_one,
    id_eq, mem_normalQuotientActionKer_iff]

/-- Faithful induced automorphism subgroup $\overline{G} \le (\Gamma_N \simeq_g \Gamma_N)$. -/
@[expose]
def normalQuotientAutSubgroup (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)} (N : Subgroup G)
    [N.Normal] : Subgroup (Γ.normalQuotient N ≃g Γ.normalQuotient N) :=
  (Γ.normalQuotientAutHom N).range

/-- Membership characterization for `SimpleGraph.normalQuotientAutSubgroup`. -/
@[simp, grind =]
lemma mem_normalQuotientAutSubgroup_iff (N : Subgroup G) [N.Normal]
    {φ : Γ.normalQuotient N ≃g Γ.normalQuotient N} :
    φ ∈ Γ.normalQuotientAutSubgroup N ↔ ∃ g : G, Γ.normalQuotientAutHom N g = φ := Iff.rfl

/-- Canonical group isomorphism $(G / K) \simeq^* \overline{G}$ on $\Gamma_N$. -/
@[expose]
noncomputable def normalQuotientAutSubgroupMulEquiv (Γ : SimpleGraph V) {G : Subgroup (Γ ≃g Γ)}
    (N : Subgroup G) [N.Normal] :
    (G ⧸ Γ.normalQuotientActionKer N) ≃* Γ.normalQuotientAutSubgroup N :=
  (QuotientGroup.quotientMulEquivOfEq (Γ.ker_normalQuotientAutHom N).symm).trans
    (QuotientGroup.quotientKerEquivRange (Γ.normalQuotientAutHom N))

/-- Forward evaluation of `Γ.normalQuotientAutSubgroupMulEquiv N` on cosets of $K$. -/
@[simp, grind =]
lemma normalQuotientAutSubgroupMulEquiv_mk_coe (N : Subgroup G) [N.Normal] (g : G) :
    ((Γ.normalQuotientAutSubgroupMulEquiv N (QuotientGroup.mk g) :
      Γ.normalQuotientAutSubgroup N) : Γ.normalQuotient N ≃g Γ.normalQuotient N) =
        Γ.normalQuotientAutHom N g := rfl

/-- Inverse evaluation of `Γ.normalQuotientAutSubgroupMulEquiv N` on image automorphisms. -/
@[simp]
lemma normalQuotientAutSubgroupMulEquiv_symm_apply_coe (N : Subgroup G) [N.Normal] (g : G) :
    (Γ.normalQuotientAutSubgroupMulEquiv N).symm ⟨Γ.normalQuotientAutHom N g, ⟨g, rfl⟩⟩ =
      QuotientGroup.mk g := by
  apply (Γ.normalQuotientAutSubgroupMulEquiv N).injective; rw [MulEquiv.apply_symm_apply]; rfl

/-- Local finiteness witness for $\Gamma_N$ on a finite vertex type. -/
@[instance_reducible]
noncomputable def normalQuotientLocallyFinite [Finite V] (Γ : SimpleGraph V)
    {G : Subgroup (Γ ≃g Γ)} (N : Subgroup G) : (Γ.normalQuotient N).LocallyFinite :=
  fun _ ↦ Fintype.ofFinite _

end SimpleGraph
