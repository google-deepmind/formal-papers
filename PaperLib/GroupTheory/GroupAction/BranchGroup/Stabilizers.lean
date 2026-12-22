module

public import PaperLib.GroupTheory.GroupAction.TruncatedTree

/-!
# Vertex and Level Stabilizers of Rooted Tree Automorphism Groups

This module develops vertex stabilizers and level stabilizers for subgroups of rooted tree
automorphism groups `TreeAut X`, building on `PaperLib.GroupTheory.GroupAction.RootedTree` and
`PaperLib.GroupTheory.GroupAction.TruncatedTree`:

1. **Vertex stabilizers (`TreeAut.vertexStabilizer`)**:
   The subgroup $\mathrm{St}_G(v) = \{g \in G \mid g(v) = v\}$, identification with
   `G ⊓ MulAction.stabilizer (TreeAut X) v`, the section homomorphism
   `vertexStabilizerRestrictHom` on $\mathrm{St}_{\mathrm{Aut}(X^*)}(v)$, and conjugation
   equivariance $\mathrm{St}_G(h(v)) = h\,\mathrm{St}_G(v)\,h^{-1}$.
2. **Level stabilizers (`TreeAut.levelStabilizer`)**:
   The subgroup $\mathrm{St}_G(n) = G \cap \ker(\mathrm{res}_n)$, characterizations via
   $\pi_n(g) = 1$, first-level permutation $\sigma_g = 1$, and word fixation on $|v| \le n$ or
   $|v| = n$, normality inside $G$, trivial intersection $\bigcap_{n \in \mathbb{N}}
   \mathrm{St}_G(n) = \bot$, the $(k + m)$ section decomposition, and finite relative indices
   $[G : \mathrm{St}_G(n)]$ and $[G : \mathrm{St}_G(v)]$ when $X$ is finite.

## Main declarations

- `TreeAut.vertexStabilizer`, `TreeAut.vertexStabilizerRestrictHom`,
  `TreeAut.vertexStabilizer_apply_eq_map_conj`, `TreeAut.levelStabilizer`,
  `TreeAut.mem_levelStabilizer_iff_levelHom`,
  `TreeAut.mem_levelStabilizer_iff_forall_length_le`, `TreeAut.iInf_levelStabilizer_eq_bot`,
  `TreeAut.mem_levelStabilizer_top_add_iff`, `TreeAut.relIndex_levelStabilizer_ne_zero`,
  `TreeAut.relIndex_vertexStabilizer_ne_zero`
-/

@[expose] public section

namespace TreeAut

/-! ### 1. Vertex Stabilizers and Level Stabilizers -/

section Stabilizers

variable {X : Type*}

/-- Vertex stabilizer $\mathrm{St}_G(v) := \{g \in G \mid g(v) = v\} \le \mathrm{Aut}(X^*)$ of a
word $v \in X^*$ in a subgroup $G \le \mathrm{Aut}(X^*)$. -/
def vertexStabilizer (G : Subgroup (TreeAut X)) (v : List X) : Subgroup (TreeAut X) where
  carrier := {g | g ∈ G ∧ g v = v}
  one_mem' := ⟨G.one_mem, one_apply v⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨G.mul_mem hg₁.1 hg₂.1, by rw [mul_apply, hg₂.2, hg₁.2]⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, by rw [inv_apply_eq_iff, hg.2]⟩

/-- Definitional unfolding of the carrier of `vertexStabilizer G v`. -/
theorem vertexStabilizer_def (G : Subgroup (TreeAut X)) (v : List X) :
    (vertexStabilizer G v : Set (TreeAut X)) = {g | g ∈ G ∧ g v = v} := rfl

/-- An element `g` lies in `vertexStabilizer G v` iff `g ∈ G` and `g v = v`. -/
@[simp, grind =]
theorem mem_vertexStabilizer_iff {G : Subgroup (TreeAut X)} {v : List X} {g : TreeAut X} :
    g ∈ vertexStabilizer G v ↔ g ∈ G ∧ g v = v := Iff.rfl

/-- An element `g` lies in `vertexStabilizer ⊤ v` iff `g v = v`. -/
@[grind =]
theorem mem_vertexStabilizer_top_iff {v : List X} {g : TreeAut X} :
    g ∈ vertexStabilizer (⊤ : Subgroup (TreeAut X)) v ↔ g v = v := by
  simp

/-- `TreeAut.vertexStabilizer G v` coincides with $G \cap \mathrm{Stab}_{\mathrm{Aut}(X^*)}(v)$. -/
theorem vertexStabilizer_eq_inf_stabilizer (G : Subgroup (TreeAut X)) (v : List X) :
    vertexStabilizer G v = G ⊓ MulAction.stabilizer (TreeAut X) v := by
  ext g
  simp [MulAction.mem_stabilizer_iff]

/-- On $\top$, `TreeAut.vertexStabilizer ⊤ v` equals `MulAction.stabilizer (TreeAut X) v`. -/
theorem vertexStabilizer_top_eq_stabilizer (v : List X) :
    vertexStabilizer (⊤ : Subgroup (TreeAut X)) v = MulAction.stabilizer (TreeAut X) v := by
  rw [vertexStabilizer_eq_inf_stabilizer, top_inf_eq]

/-- Every vertex stabilizer $\mathrm{St}_G(v)$ is contained in $G$. -/
theorem vertexStabilizer_le (G : Subgroup (TreeAut X)) (v : List X) :
    vertexStabilizer G v ≤ G := fun _ hg ↦ hg.1

/-- `vertexStabilizer G v` is the intersection of `G` with `vertexStabilizer ⊤ v`. -/
theorem vertexStabilizer_eq_inf_top (G : Subgroup (TreeAut X)) (v : List X) :
    vertexStabilizer G v = G ⊓ vertexStabilizer ⊤ v := by
  ext g; simp

/-- Vertex stabilizers are monotone in the subgroup `G`. -/
theorem vertexStabilizer_mono {G H : Subgroup (TreeAut X)} (hGH : G ≤ H) (v : List X) :
    vertexStabilizer G v ≤ vertexStabilizer H v :=
  fun _ hg ↦ ⟨hGH hg.1, hg.2⟩

/-- The vertex stabilizer of the root `[]` in `G` is `G` itself. -/
@[simp, grind =]
theorem vertexStabilizer_nil (G : Subgroup (TreeAut X)) : vertexStabilizer G [] = G := by
  ext g; simp

/-- Section group homomorphism $\mathrm{St}_{\mathrm{Aut}(X^*)}(v) \to \mathrm{Aut}(X^*)$ sending
$g \mapsto g|_v$. -/
def vertexStabilizerRestrictHom (v : List X) :
    vertexStabilizer (⊤ : Subgroup (TreeAut X)) v →* TreeAut X where
  toFun g := g.val.restrict v
  map_one' := one_restrict v
  map_mul' g₁ g₂ := by
    have hg₂ : g₂.val v = v := (mem_vertexStabilizer_top_iff.mp g₂.property)
    change (g₁.val * g₂.val).restrict v = g₁.val.restrict v * g₂.val.restrict v
    rw [restrict_mul, hg₂]

/-- Evaluation of `vertexStabilizerRestrictHom v` takes the section at `v`. -/
@[simp, grind =]
theorem vertexStabilizerRestrictHom_apply (v : List X)
    (g : vertexStabilizer (⊤ : Subgroup (TreeAut X)) v) :
    vertexStabilizerRestrictHom v g = g.val.restrict v := rfl

/-- Conjugation formula on $\mathrm{Aut}(X^*)$:
$\mathrm{St}_{\mathrm{Aut}(X^*)}(h(v)) = h\,\mathrm{St}_{\mathrm{Aut}(X^*)}(v)\,h^{-1}$. -/
theorem vertexStabilizer_top_apply (h : TreeAut X) (v : List X) :
    vertexStabilizer (⊤ : Subgroup (TreeAut X)) (h v) =
      (vertexStabilizer ⊤ v).map (MulAut.conj h).toMonoidHom := by
  ext g
  rw [mem_vertexStabilizer_top_iff, Subgroup.mem_map]
  refine ⟨fun hg ↦ ⟨h⁻¹ * g * h, ?_, ?_⟩, ?_⟩
  · rw [mem_vertexStabilizer_top_iff, mul_apply, mul_apply, hg, inv_apply_self]
  · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul, mul_inv_cancel_right]
  · rintro ⟨k, hk, rfl⟩
    rw [mem_vertexStabilizer_top_iff] at hk
    simp [MulAut.conj_apply, hk]

/-- Elementwise conjugation law for vertex stabilizers when $h \in G$:
$g \in \mathrm{St}_G(h(v)) \iff h^{-1} g h \in \mathrm{St}_G(v)$. -/
theorem mem_vertexStabilizer_apply_iff {G : Subgroup (TreeAut X)} {h : TreeAut X} (hh : h ∈ G)
    (v : List X) {g : TreeAut X} :
    g ∈ vertexStabilizer G (h v) ↔ h⁻¹ * g * h ∈ vertexStabilizer G v := by
  refine ⟨fun ⟨hgG, hgv⟩ ↦ ⟨G.mul_mem (G.mul_mem (G.inv_mem hh) hgG) hh, ?_⟩,
    fun ⟨hconjG, hconjv⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [mul_apply, mul_apply, hgv, inv_apply_self]
  · have hg_eq : g = h * (h⁻¹ * g * h) * h⁻¹ := by simp [mul_assoc]
    rw [hg_eq]
    exact G.mul_mem (G.mul_mem hh hconjG) (G.inv_mem hh)
  · rw [mul_apply, mul_apply, inv_apply_eq_iff] at hconjv
    exact hconjv

/-- Conjugation equivariance $\mathrm{St}_G(h(v)) = h\,\mathrm{St}_G(v)\,h^{-1}$ for $h \in G$. -/
theorem vertexStabilizer_apply_eq_map_conj {G : Subgroup (TreeAut X)} {h : TreeAut X} (hh : h ∈ G)
    (v : List X) :
    vertexStabilizer G (h v) = (vertexStabilizer G v).map (MulAut.conj h).toMonoidHom := by
  ext g
  rw [mem_vertexStabilizer_apply_iff hh, Subgroup.mem_map]
  refine ⟨fun hg ↦ ⟨h⁻¹ * g * h, hg, ?_⟩, ?_⟩
  · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel,
      one_mul, mul_inv_cancel_right]
  · rintro ⟨k, hk, rfl⟩
    rwa [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← mul_assoc, ← mul_assoc, inv_mul_cancel,
      one_mul, inv_mul_cancel_right]

/-- Level-$n$ stabilizer $\mathrm{St}_G(n) := G \cap \ker(\mathrm{res}_n) \le \mathrm{Aut}(X^*)$. -/
def levelStabilizer (G : Subgroup (TreeAut X)) (n : ℕ) : Subgroup (TreeAut X) :=
  G ⊓ (TreeAut.truncHom n).ker

/-- Definitional unfolding of `levelStabilizer G n` as `G ⊓ (TreeAut.truncHom n).ker`. -/
theorem levelStabilizer_def (G : Subgroup (TreeAut X)) (n : ℕ) :
    levelStabilizer G n = G ⊓ (TreeAut.truncHom n).ker := rfl

/-- The `n`-th level stabilizer of `⊤` is the kernel of `TreeAut.truncHom n`. -/
@[simp, grind =]
theorem levelStabilizer_top_eq_ker (n : ℕ) :
    levelStabilizer (⊤ : Subgroup (TreeAut X)) n = (TreeAut.truncHom n).ker :=
  top_inf_eq _

/-- Every level-$n$ stabilizer $\mathrm{St}_G(n)$ is contained in $G$. -/
theorem levelStabilizer_le (G : Subgroup (TreeAut X)) (n : ℕ) : levelStabilizer G n ≤ G :=
  inf_le_left

/-- `levelStabilizer G n` is the intersection of `G` with `levelStabilizer ⊤ n`. -/
theorem levelStabilizer_eq_inf_top (G : Subgroup (TreeAut X)) (n : ℕ) :
    levelStabilizer G n = G ⊓ levelStabilizer ⊤ n := by
  rw [levelStabilizer_top_eq_ker]; rfl

/-- Level stabilizers are monotone in the subgroup `G`. -/
theorem levelStabilizer_mono {G H : Subgroup (TreeAut X)} (hGH : G ≤ H) (n : ℕ) :
    levelStabilizer G n ≤ levelStabilizer H n :=
  inf_le_inf_right _ hGH

/-- An element `g` lies in `levelStabilizer G n` iff `g ∈ G` and `truncHom n g = 1`. -/
@[simp, grind =]
theorem mem_levelStabilizer_iff_truncHom {G : Subgroup (TreeAut X)} {n : ℕ} {g : TreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ TreeAut.truncHom n g = 1 := Iff.rfl

/-- Characterization of $\mathrm{St}_G(n)$ via the level-$n$ action homomorphism:
$g \in \mathrm{St}_G(n) \iff g \in G \land \pi_n(g) = 1$. -/
theorem mem_levelStabilizer_iff_levelHom {G : Subgroup (TreeAut X)} {n : ℕ} {g : TreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ levelHom n g = 1 := by
  rw [mem_levelStabilizer_iff_truncHom, ← TruncatedTreeAut.bottomHom_injective.eq_iff, map_one,
    TruncatedTreeAut.bottomHom_truncHom]

/-- An element `g` lies in `levelStabilizer ⊤ n` iff `levelHom n g = 1`. -/
@[grind =]
theorem mem_levelStabilizer_top_iff_levelHom {n : ℕ} {g : TreeAut X} :
    g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) n ↔ levelHom n g = 1 := by
  rw [mem_levelStabilizer_iff_levelHom, and_iff_right (Subgroup.mem_top g)]

/-- Characterization of $\mathrm{St}_G(n)$ via word fixation up to length $n$:
$g \in \mathrm{St}_G(n) \iff g \in G \land (\forall v \in X^*,\; |v| \le n \implies g(v) = v)$. -/
theorem mem_levelStabilizer_iff_forall_length_le {G : Subgroup (TreeAut X)} {n : ℕ}
    {g : TreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ ∀ v : List X, v.length ≤ n → g v = v := by
  rw [mem_levelStabilizer_iff_truncHom]
  refine and_congr_right' ⟨fun h v hv ↦ ?_, fun h ↦ TruncatedTreeAut.ext fun k u ↦ ?_⟩
  · have hk := DFunLike.congr_fun
      (congrArg (TruncatedTreeAut.levelHom ⟨v.length, Nat.lt_succ_of_le hv⟩) h) ⟨v, rfl⟩
    exact congrArg Subtype.val hk
  · exact Subtype.ext (h u.val (u.property.trans_le (Nat.le_of_lt_succ k.isLt)))

/-- Characterization of $\mathrm{St}_G(n)$ via word fixation at exact length $n$:
$g \in \mathrm{St}_G(n) \iff g \in G \land (\forall v \in X^*,\; |v| = n \implies g(v) = v)$. -/
theorem mem_levelStabilizer_iff_forall_length_eq {G : Subgroup (TreeAut X)} {n : ℕ}
    {g : TreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ ∀ v : List X, v.length = n → g v = v := by
  rw [mem_levelStabilizer_iff_levelHom]
  refine and_congr_right' ⟨fun h v hv ↦ ?_, fun h ↦ Equiv.ext fun u ↦ ?_⟩
  · exact congrArg Subtype.val (DFunLike.congr_fun h ⟨v, hv⟩)
  · exact Subtype.ext (h u.val u.property)

/-- The level-`0` stabilizer of `G` is `G` itself. -/
@[simp, grind =]
theorem levelStabilizer_zero (G : Subgroup (TreeAut X)) : levelStabilizer G 0 = G := by
  ext g
  rw [mem_levelStabilizer_iff_forall_length_eq]
  simp [List.length_eq_zero_iff]

/-- Characterization of the first-level stabilizer $\mathrm{St}_G(1)$ via $\sigma_g = 1$. -/
theorem mem_levelStabilizer_one_iff {G : Subgroup (TreeAut X)} {g : TreeAut X} :
    g ∈ levelStabilizer G 1 ↔ g ∈ G ∧ g.firstLevelPerm = 1 := by
  rw [mem_levelStabilizer_iff_forall_length_eq]
  refine and_congr_right' ⟨fun h ↦ Equiv.ext fun x ↦ ?_, fun h v hv ↦ ?_⟩
  · have hx := h [x] rfl
    rw [apply_singleton, List.singleton_inj] at hx
    exact hx
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hv
    rw [apply_singleton, h, Equiv.Perm.one_apply]

/-- Level stabilizers form a descending filtration: $m \le n \implies \mathrm{St}_G(n) \le
\mathrm{St}_G(m)$. -/
theorem levelStabilizer_antitone (G : Subgroup (TreeAut X)) {m n : ℕ} (h : m ≤ n) :
    levelStabilizer G n ≤ levelStabilizer G m := fun _ hg ↦ by
  rw [mem_levelStabilizer_iff_forall_length_le] at hg ⊢
  exact ⟨hg.1, fun v hv ↦ hg.2 v (hv.trans h)⟩

/-- Whenever $|v| \le n$, the level-$n$ stabilizer fixes $v$:
$\mathrm{St}_G(n) \le \mathrm{St}_G(v)$. -/
theorem levelStabilizer_le_vertexStabilizer_of_length_le (G : Subgroup (TreeAut X)) {v : List X}
    {n : ℕ} (hv : v.length ≤ n) : levelStabilizer G n ≤ vertexStabilizer G v := fun _ hg ↦ by
  rw [mem_levelStabilizer_iff_forall_length_le] at hg
  exact ⟨hg.1, hg.2 v hv⟩

/-- The level-$|v|$ stabilizer is contained in the vertex stabilizer $\mathrm{St}_G(v)$. -/
theorem levelStabilizer_le_vertexStabilizer (G : Subgroup (TreeAut X)) (v : List X) :
    levelStabilizer G v.length ≤ vertexStabilizer G v :=
  levelStabilizer_le_vertexStabilizer_of_length_le G le_rfl

/-- The full level-$n$ stabilizer $\mathrm{St}_{\mathrm{Aut}(X^*)}(n)$ is normal in
$\mathrm{Aut}(X^*)$. -/
instance instNormalLevelStabilizerTop (n : ℕ) :
    (levelStabilizer (⊤ : Subgroup (TreeAut X)) n).Normal := by
  rw [levelStabilizer_top_eq_ker]
  infer_instance

/-- For every subgroup $G \le \mathrm{Aut}(X^*)$, the level-$n$ stabilizer $\mathrm{St}_G(n)$ is a
normal subgroup inside $G$. -/
instance instNormalLevelStabilizerSubgroupOf (G : Subgroup (TreeAut X)) (n : ℕ) :
    ((levelStabilizer G n).subgroupOf G).Normal := by
  rw [levelStabilizer_eq_inf_top, Subgroup.inf_subgroupOf_left]
  infer_instance

/-- The intersection of all level stabilizers is trivial:
$\bigcap_{n \in \mathbb{N}} \mathrm{St}_G(n) = \{1\}$. -/
theorem iInf_levelStabilizer_eq_bot (G : Subgroup (TreeAut X)) :
    (⨅ n : ℕ, levelStabilizer G n) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  refine ext fun v ↦ ?_
  change g v = v
  exact (mem_levelStabilizer_iff_forall_length_le.mp
    (Subgroup.mem_iInf.mp hg v.length)).2 v le_rfl

/-- Section decomposition of level stabilizers at depth $k + m$:
$g \in \mathrm{St}_{\mathrm{Aut}(X^*)}(k + m) \iff g \in \mathrm{St}_{\mathrm{Aut}(X^*)}(k) \land
(\forall v \in X^k,\; g|_v \in \mathrm{St}_{\mathrm{Aut}(X^*)}(m))$. -/
theorem mem_levelStabilizer_top_add_iff (k m : ℕ) (g : TreeAut X) :
    g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) (k + m) ↔
      g ∈ levelStabilizer ⊤ k ∧
        ∀ v : List.Vector X k, g.restrict v.toList ∈ levelStabilizer ⊤ m := by
  simp only [mem_levelStabilizer_iff_forall_length_le, Subgroup.mem_top, true_and]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (by omega), fun v w hw ↦ ?_⟩, fun ⟨hk, hm⟩ u hu ↦ ?_⟩
  · have hvw : g (v.toList ++ w) = v.toList ++ w :=
      h _ (by rw [List.length_append, v.toList_length]; omega)
    have hv : g v.toList = v.toList := h _ (by rw [v.toList_length]; omega)
    rw [apply_append, hv] at hvw
    exact List.append_cancel_left hvw
  · by_cases huk : u.length ≤ k
    · exact hk u huk
    · let v : List.Vector X k := ⟨u.take k, by rw [List.length_take]; omega⟩
      have hu_eq : u = v.toList ++ u.drop k := (List.take_append_drop k u).symm
      have hdrop : (u.drop k).length ≤ m := by rw [List.length_drop]; omega
      conv_lhs => rw [hu_eq]
      rw [apply_append, hk v.toList (by rw [v.toList_length]), hm v (u.drop k) hdrop, ← hu_eq]

/-- Over a finite alphabet $X$, $\mathrm{St}_{\mathrm{Aut}(X^*)}(n)$ has finite index in
$\mathrm{Aut}(X^*)$. -/
instance instFiniteIndexLevelStabilizerTop [Finite X] (n : ℕ) :
    (levelStabilizer (⊤ : Subgroup (TreeAut X)) n).FiniteIndex := by
  rw [levelStabilizer_top_eq_ker]
  infer_instance

/-- Over a finite alphabet $X$, $\mathrm{St}_G(n)$ has finite index inside $G$. -/
instance instFiniteIndexLevelStabilizerSubgroupOf [Finite X] (G : Subgroup (TreeAut X)) (n : ℕ) :
    ((levelStabilizer G n).subgroupOf G).FiniteIndex := by
  rw [levelStabilizer_eq_inf_top, Subgroup.inf_subgroupOf_left]
  infer_instance

/-- Over a finite alphabet $X$, the relative index $[G : \mathrm{St}_G(n)]$ is finite (nonzero in
`Nat`-valued `Subgroup.relIndex`). -/
theorem relIndex_levelStabilizer_ne_zero [Finite X] (G : Subgroup (TreeAut X)) (n : ℕ) :
    (levelStabilizer G n).relIndex G ≠ 0 :=
  Subgroup.index_ne_zero

/-- Over a finite alphabet $X$, $\mathrm{St}_{\mathrm{Aut}(X^*)}(v)$ has finite index in
$\mathrm{Aut}(X^*)$. -/
instance instFiniteIndexVertexStabilizerTop [Finite X] (v : List X) :
    (vertexStabilizer (⊤ : Subgroup (TreeAut X)) v).FiniteIndex :=
  Subgroup.finiteIndex_of_le (levelStabilizer_le_vertexStabilizer ⊤ v)

/-- Over a finite alphabet $X$, $\mathrm{St}_G(v)$ has finite index inside $G$. -/
instance instFiniteIndexVertexStabilizerSubgroupOf [Finite X] (G : Subgroup (TreeAut X))
    (v : List X) : ((vertexStabilizer G v).subgroupOf G).FiniteIndex :=
  Subgroup.finiteIndex_of_le
    (Subgroup.subgroupOf_mono G (levelStabilizer_le_vertexStabilizer G v))

/-- Over a finite alphabet $X$, the relative index $[G : \mathrm{St}_G(v)]$ is finite (nonzero in
`Nat`-valued `Subgroup.relIndex`). -/
theorem relIndex_vertexStabilizer_ne_zero [Finite X] (G : Subgroup (TreeAut X)) (v : List X) :
    (vertexStabilizer G v).relIndex G ≠ 0 :=
  Subgroup.index_ne_zero

end Stabilizers

end TreeAut
