module

public import PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Truncated

/-!
# Vertex, Level, and Rigid Stabilizers, and Branch Subgroups of Spherically Homogeneous Trees

This module develops vertex stabilizers, level stabilizers, canonical rigid lifts, rigid vertex and
level stabilizers, inductive level transitivity, and branch subgroups for spherically homogeneous
rooted tree automorphism groups `SeqTreeAut X`, building on
`PaperLib.GroupTheory.GroupAction.RootedTree.SphericallyHomogeneous.Truncated`:

1. **Vertex and level stabilizers (`SeqTreeAut.vertexStabilizer`, `SeqTreeAut.levelStabilizer`)**:
   $\mathrm{St}_G(v) = \{g \in G \mid g \cdot v = v\}$ with `vertexStabilizerRestrictHom` and
   conjugation equivariance; $\mathrm{St}_G(n) = G \cap \ker(\mathrm{res}_n)$, characterizations,
   normality, $\bigcap_n \mathrm{St}_G(n) = \bot$, $(k + m)$ section decomposition, and finite
   relative indices over levelwise finite alphabets.
2. **Canonical rigid lifts and rigid stabilizers**:
   `SeqTreeAut.rigidLift`, `rigidLiftLetter`, `SeqTreeAut.rigidVertexStabilizer`,
   `rigidVertexStabilizerMulEquiv : rigidVertexStabilizer G v ≃* rigidSectionSubgroup G v`,
   `SeqTreeAut.rigidLevelStabilizer`, and disjoint-subtree commutativity.
3. **Inductive level transitivity and branch subgroups**:
   `SeqTreeAut.vertexStabilizerSectionSubgroup`, `actsTransitivelyOnLevel_add_iff`,
   `actsTransitivelyOnLevel_succ_iff`, `isLevelTransitive_of_section`,
   `SeqTreeAut.IsBranchSubgroup`, infiniteness and non-commutativity, and positive/negative
   subgroup witnesses (`SeqTreeAut.isBranchSubgroup_top`, `SeqTreeAut.not_isBranchSubgroup_bot`).

## Main declarations

- `SeqTreeAut.vertexStabilizer`, `SeqTreeAut.vertexStabilizerRestrictHom`,
  `SeqTreeAut.vertexStabilizer_apply_eq_map_conj`
- `SeqTreeAut.levelStabilizer`, `SeqTreeAut.mem_levelStabilizer_iff_forall_fst_le`,
  `SeqTreeAut.mem_levelStabilizer_iff_levelHom`,
  `SeqTreeAut.levelStabilizer_eq_iInf_vertexStabilizer`, `SeqTreeAut.iInf_levelStabilizer_eq_bot`,
  `SeqTreeAut.mem_levelStabilizer_top_add_iff`, `SeqTreeAut.relIndex_levelStabilizer_ne_zero`,
  `SeqTreeAut.relIndex_vertexStabilizer_ne_zero`
- `SeqTreeAut.rigidLift`, `SeqTreeAut.rigidLift_append`, `SeqTreeAut.rigidLift_nil`,
  `SeqTreeAut.rigidLiftLetter`, `SeqTreeAut.rigidLiftLetter_eq_wreathMk`,
  `SeqTreeAut.rigidVertexStabilizer`, `SeqTreeAut.mem_rigidVertexStabilizer_iff_restrict`,
  `SeqTreeAut.rigidVertexStabilizer_apply_eq_map_conj`, `SeqTreeAut.rigidSectionSubgroup`,
  `SeqTreeAut.rigidVertexStabilizerMulEquiv`, `SeqTreeAut.rigidLevelStabilizer`,
  `SeqTreeAut.commute_of_mem_rigidVertexStabilizer_of_incomparable`
- `SeqTreeAut.vertexStabilizerSectionSubgroup`, `SeqTreeAut.actsTransitivelyOnLevel_add_iff`,
  `SeqTreeAut.actsTransitivelyOnLevel_succ_iff`, `SeqTreeAut.isLevelTransitive_of_section`,
  `SeqTreeAut.IsBranchSubgroup`, `SeqTreeAut.IsBranchSubgroup.infinite`,
  `SeqTreeAut.IsBranchSubgroup.not_isMulCommutative`, `SeqTreeAut.isBranchSubgroup_top`,
  `SeqTreeAut.not_isBranchSubgroup_bot`

## References

* Alex Bishop, Eduard Schesler, *A branch group with unsolvable conjugacy problem*,
  arXiv:2509.12161 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped SeqTreeWord

/-! ### 0. Auxiliary Level-Word and Prefix Helpers -/

private lemma levelWord_append_inj {X : ℕ → Type*} {ℓ d : ℕ} {v₁ v₂ : LevelWord X ℓ}
    {u₁ u₂ : LevelWord (SeqTreeShift X ℓ) d}
    (h : LevelWord.append v₁ u₁ = LevelWord.append v₂ u₂) : v₁ = v₂ ∧ u₁ = u₂ :=
  ⟨funext fun i ↦ by simpa [LevelWord.append_castAdd] using congrFun h (Fin.castAdd d i),
   funext fun i ↦ by simpa [LevelWord.append_natAdd] using congrFun h (Fin.natAdd ℓ i)⟩

private lemma seqTreeWord_eq_of_isPrefix_of_fst_eq {X : ℕ → Type*} {u v : SeqTreeWord X}
    (hp : u ≤_pref v) (hlen : u.1 = v.1) : u = v :=
  SeqTreeWord.ext hlen fun i hi ↦ hp.2 ⟨i, hi⟩

private lemma seqTreeWord_isPrefix_levelWord_iff {X : ℕ → Type*} {ℓ : ℕ}
    {u v : LevelWord X ℓ} : ((⟨ℓ, u⟩ : SeqTreeWord X) ≤_pref ⟨ℓ, v⟩) ↔ u = v :=
  ⟨fun h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (seqTreeWord_eq_of_isPrefix_of_fst_eq h rfl)).2,
    fun h ↦ h ▸ SeqTreeWord.IsPrefix.refl _⟩

private lemma seqTreeWord_not_both_isPrefix_of_incomparable {X : ℕ → Type*}
    {u v z : SeqTreeWord X} (huv : ¬ u ≤_pref v) (hvu : ¬ v ≤_pref u)
    (huz : u ≤_pref z) (hvz : v ≤_pref z) : False := by
  rcases le_total u.1 v.1 with hle | hle
  · exact huv ⟨hle, fun i ↦ (huz.2 i).trans (hvz.2 ⟨i.val, lt_of_lt_of_le i.isLt hle⟩).symm⟩
  · exact hvu ⟨hle, fun i ↦ (hvz.2 i).trans (huz.2 ⟨i.val, lt_of_lt_of_le i.isLt hle⟩).symm⟩

private def levelWordRelabelEquiv {X Y : ℕ → Type*} (e : ∀ n, X n ≃ Y n) (n : ℕ) :
    LevelWord X n ≃ LevelWord Y n where
  toFun v i := e i.val (v i)
  invFun v i := (e i.val).symm (v i)
  left_inv v := funext fun i ↦ (e i.val).symm_apply_apply (v i)
  right_inv v := funext fun i ↦ (e i.val).apply_symm_apply (v i)

namespace SeqTreeAut

/-! ### 1. Vertex and Level Stabilizers -/

section Stabilizers

variable {X : ℕ → Type*}

/-- Vertex stabilizer $\mathrm{St}_G(v) := \{g \in G \mid g \cdot v = v\} \le
\mathrm{Aut}(\mathcal{T}_X)$. -/
@[expose] def vertexStabilizer (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    Subgroup (SeqTreeAut X) where
  carrier := {g | g ∈ G ∧ g • v = v}
  one_mem' := ⟨G.one_mem, one_smul _ v⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨G.mul_mem hg₁.1 hg₂.1, by rw [mul_smul, hg₂.2, hg₁.2]⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, by rw [inv_smul_eq_iff, hg.2]⟩

/-- Definitional unfolding of `SeqTreeAut.vertexStabilizer`. -/
theorem vertexStabilizer_def (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    (vertexStabilizer G v : Set (SeqTreeAut X)) = {g | g ∈ G ∧ g • v = v} := rfl

@[simp, grind =]
theorem mem_vertexStabilizer_iff {G : Subgroup (SeqTreeAut X)} {ℓ : ℕ} {v : LevelWord X ℓ}
    {g : SeqTreeAut X} : g ∈ vertexStabilizer G v ↔ g ∈ G ∧ g • v = v := Iff.rfl

@[grind =]
theorem mem_vertexStabilizer_top_iff {ℓ : ℕ} {v : LevelWord X ℓ} {g : SeqTreeAut X} :
    g ∈ vertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) v ↔ g • v = v := by simp

theorem vertexStabilizer_eq_inf_stabilizer (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) : vertexStabilizer G v = G ⊓ MulAction.stabilizer (SeqTreeAut X) v := by
  ext g; simp [MulAction.mem_stabilizer_iff]

theorem vertexStabilizer_top_eq_stabilizer {ℓ : ℕ} (v : LevelWord X ℓ) :
    vertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) v = MulAction.stabilizer (SeqTreeAut X) v := by
  rw [vertexStabilizer_eq_inf_stabilizer, top_inf_eq]

theorem vertexStabilizer_le (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    vertexStabilizer G v ≤ G := fun _ hg ↦ hg.1

theorem vertexStabilizer_eq_inf_top (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    vertexStabilizer G v = G ⊓ vertexStabilizer ⊤ v := by ext g; simp

theorem vertexStabilizer_mono {G H : Subgroup (SeqTreeAut X)} (hGH : G ≤ H) {ℓ : ℕ}
    (v : LevelWord X ℓ) : vertexStabilizer G v ≤ vertexStabilizer H v :=
  fun _ hg ↦ ⟨hGH hg.1, hg.2⟩

@[simp, grind =]
theorem vertexStabilizer_nil (G : Subgroup (SeqTreeAut X)) (v : LevelWord X 0) :
    vertexStabilizer G v = G := by ext g; simp [Subsingleton.elim (g • v) v]

/-- Section homomorphism $\mathrm{St}_{\mathrm{Aut}(\mathcal{T}_X)}(v) \to
\mathrm{Aut}(\mathcal{T}_{X^{[\ell]}})$ sending $g \mapsto g|_v$. -/
@[expose] def vertexStabilizerRestrictHom {ℓ : ℕ} (v : LevelWord X ℓ) :
    vertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) v →* SeqTreeAut (SeqTreeShift X ℓ) where
  toFun g := g.val.restrict v
  map_one' := one_restrict v
  map_mul' g₁ g₂ := by
    have hg₂ : g₂.val • v = v := mem_vertexStabilizer_top_iff.mp g₂.property
    change (g₁.val * g₂.val).restrict v = g₁.val.restrict v * g₂.val.restrict v
    rw [restrict_mul, hg₂]

@[simp, grind =]
theorem vertexStabilizerRestrictHom_apply {ℓ : ℕ} (v : LevelWord X ℓ)
    (g : vertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) v) :
    vertexStabilizerRestrictHom v g = g.val.restrict v := rfl

theorem mem_vertexStabilizer_apply_iff {G : Subgroup (SeqTreeAut X)} {h : SeqTreeAut X}
    (hh : h ∈ G) {ℓ : ℕ} (v : LevelWord X ℓ) {g : SeqTreeAut X} :
    g ∈ vertexStabilizer G (h • v) ↔ h⁻¹ * g * h ∈ vertexStabilizer G v := by
  refine ⟨fun ⟨hgG, hgv⟩ ↦ ⟨G.mul_mem (G.mul_mem (G.inv_mem hh) hgG) hh, by
    rw [mul_smul, mul_smul, hgv, inv_smul_smul]⟩, fun ⟨hcG, hcv⟩ ↦ ⟨?_, ?_⟩⟩
  · have hg_eq : g = h * (h⁻¹ * g * h) * h⁻¹ := by simp [mul_assoc]
    exact hg_eq ▸ G.mul_mem (G.mul_mem hh hcG) (G.inv_mem hh)
  · rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hcv

/-- Conjugation equivariance $\mathrm{St}_G(h \cdot v) = h\,\mathrm{St}_G(v)\,h^{-1}$. -/
theorem vertexStabilizer_apply_eq_map_conj {G : Subgroup (SeqTreeAut X)} {h : SeqTreeAut X}
    (hh : h ∈ G) {ℓ : ℕ} (v : LevelWord X ℓ) :
    vertexStabilizer G (h • v) = (vertexStabilizer G v).map (MulAut.conj h).toMonoidHom := by
  ext g; rw [mem_vertexStabilizer_apply_iff hh, Subgroup.mem_map]
  exact ⟨fun hg ↦ ⟨h⁻¹ * g * h, hg, by simp [MulAut.conj_apply, mul_assoc]⟩,
    fun ⟨k, hk, hkg⟩ ↦ by subst hkg; simpa [MulAut.conj_apply, mul_assoc] using hk⟩

theorem vertexStabilizer_top_apply (h : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ) :
    vertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) (h • v) =
      (vertexStabilizer ⊤ v).map (MulAut.conj h).toMonoidHom :=
  vertexStabilizer_apply_eq_map_conj (Subgroup.mem_top h) v

/-- Level-$n$ stabilizer $\mathrm{St}_G(n) := G \cap \ker(\mathrm{res}_n) \le
\mathrm{Aut}(\mathcal{T}_X)$. -/
@[expose] def levelStabilizer (G : Subgroup (SeqTreeAut X)) (n : ℕ) : Subgroup (SeqTreeAut X) :=
  G ⊓ (SeqTreeAut.truncHom n).ker

/-- Definitional unfolding of `SeqTreeAut.levelStabilizer G n`. -/
theorem levelStabilizer_def (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    levelStabilizer G n = G ⊓ (SeqTreeAut.truncHom n).ker := rfl

@[simp, grind =]
theorem levelStabilizer_top_eq_ker (n : ℕ) :
    levelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n = (SeqTreeAut.truncHom n).ker := top_inf_eq _

theorem levelStabilizer_le (G : Subgroup (SeqTreeAut X)) (n : ℕ) : levelStabilizer G n ≤ G :=
  inf_le_left

theorem levelStabilizer_eq_inf_top (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    levelStabilizer G n = G ⊓ levelStabilizer ⊤ n := by rw [levelStabilizer_top_eq_ker]; rfl

theorem levelStabilizer_mono {G H : Subgroup (SeqTreeAut X)} (hGH : G ≤ H) (n : ℕ) :
    levelStabilizer G n ≤ levelStabilizer H n := inf_le_inf_right _ hGH

@[simp, grind =]
theorem mem_levelStabilizer_iff_truncHom {G : Subgroup (SeqTreeAut X)} {n : ℕ} {g : SeqTreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ SeqTreeAut.truncHom n g = 1 := Iff.rfl

/-- Characterization of $\mathrm{St}_G(n)$ via word fixation up to length $n$. -/
theorem mem_levelStabilizer_iff_forall_fst_le {G : Subgroup (SeqTreeAut X)} {n : ℕ}
    {g : SeqTreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ ∀ v : SeqTreeWord X, v.1 ≤ n → g v = v := by
  rw [mem_levelStabilizer_iff_truncHom]
  refine and_congr_right' ⟨fun h ⟨k, v⟩ hk ↦ ?_, fun h ↦ SeqTruncatedTreeAut.ext fun k v ↦ ?_⟩
  · have htr := DFunLike.congr_fun
      (congrArg (SeqTruncatedTreeAut.levelHom ⟨k, Nat.lt_succ_of_le hk⟩) h) v
    rw [levelHom_truncHom, map_one, Equiv.Perm.one_apply] at htr
    simpa [mk_levelHom] using congrArg (fun w : LevelWord X k ↦ (⟨k, w⟩ : SeqTreeWord X)) htr
  · have hv := h ⟨k.val, v⟩ (Nat.le_of_lt_succ k.isLt); rw [← mk_levelHom] at hv
    simpa [levelHom_truncHom] using eq_of_heq (Sigma.mk.inj_iff.mp hv).2

/-- When every $X_k$ is nonempty, $\mathrm{St}_G(n)$ is characterized by $\pi_n(g) = 1$. -/
theorem mem_levelStabilizer_iff_levelHom [∀ k, Nonempty (X k)] {G : Subgroup (SeqTreeAut X)}
    {n : ℕ} {g : SeqTreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ levelHom n g = 1 := by
  rw [mem_levelStabilizer_iff_truncHom, ← SeqTruncatedTreeAut.bottomHom_injective.eq_iff, map_one,
    bottomHom_truncHom]

@[grind =]
theorem mem_levelStabilizer_top_iff_levelHom [∀ k, Nonempty (X k)] {n : ℕ} {g : SeqTreeAut X} :
    g ∈ levelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n ↔ levelHom n g = 1 := by
  rw [mem_levelStabilizer_iff_levelHom, and_iff_right (Subgroup.mem_top g)]

theorem mem_levelStabilizer_iff_forall_levelWord [∀ k, Nonempty (X k)]
    {G : Subgroup (SeqTreeAut X)} {n : ℕ} {g : SeqTreeAut X} :
    g ∈ levelStabilizer G n ↔ g ∈ G ∧ ∀ v : LevelWord X n, g • v = v := by
  rw [mem_levelStabilizer_iff_levelHom]
  exact and_congr_right' ⟨fun h v ↦ by rw [smul_levelWord_def, h, Equiv.Perm.one_apply],
    fun h ↦ Equiv.ext h⟩

/-- When every $X_k$ is nonempty, $\mathrm{St}_G(n) = \bigcap_{v \in X^n} \mathrm{St}_G(v)$. -/
theorem levelStabilizer_eq_iInf_vertexStabilizer [∀ k, Nonempty (X k)]
    (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    levelStabilizer G n = ⨅ v : LevelWord X n, vertexStabilizer G v := by
  ext g; rw [mem_levelStabilizer_iff_forall_levelWord, Subgroup.mem_iInf]
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (LevelWord X n))
  exact ⟨fun ⟨hgG, hfix⟩ v ↦ ⟨hgG, hfix v⟩, fun h ↦ ⟨(h v₀).1, fun v ↦ (h v).2⟩⟩

@[simp, grind =]
theorem levelStabilizer_zero (G : Subgroup (SeqTreeAut X)) : levelStabilizer G 0 = G := by
  ext g; rw [mem_levelStabilizer_iff_forall_fst_le]
  exact ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, fun v hv ↦ by
    rw [SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr (Nat.eq_zero_of_le_zero hv), apply_nil]⟩⟩

theorem mem_levelStabilizer_one_iff {G : Subgroup (SeqTreeAut X)} {g : SeqTreeAut X} :
    g ∈ levelStabilizer G 1 ↔ g ∈ G ∧ g.firstLevelPerm = 1 := by
  rw [mem_levelStabilizer_iff_forall_fst_le]
  refine and_congr_right' ⟨fun h ↦ Equiv.ext fun x ↦ ?_, fun h ⟨k, v⟩ hk ↦ ?_⟩
  · have hx := h ⟨1, LevelWord.singletonEquiv x⟩ le_rfl
    rw [← mk_smul_levelWord, smul_singletonEquiv] at hx
    exact LevelWord.singletonEquiv.injective (eq_of_heq (Sigma.mk.inj_iff.mp hx).2)
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · have hnil : (⟨0, v⟩ : SeqTreeWord X) = SeqTreeWord.nil :=
        SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr rfl
      rw [hnil, apply_nil]
    · obtain ⟨x, rfl⟩ := LevelWord.singletonEquiv.surjective v
      rw [← mk_smul_levelWord, smul_singletonEquiv, h, Equiv.Perm.one_apply]

theorem levelStabilizer_antitone (G : Subgroup (SeqTreeAut X)) {m n : ℕ} (h : m ≤ n) :
    levelStabilizer G n ≤ levelStabilizer G m := fun _ hg ↦ by
  rw [mem_levelStabilizer_iff_forall_fst_le] at hg ⊢
  exact ⟨hg.1, fun v hv ↦ hg.2 v (hv.trans h)⟩

theorem levelStabilizer_le_vertexStabilizer_of_le (G : Subgroup (SeqTreeAut X)) {ℓ n : ℕ}
    (h : ℓ ≤ n) (v : LevelWord X ℓ) : levelStabilizer G n ≤ vertexStabilizer G v := fun g hg ↦ by
  rw [mem_levelStabilizer_iff_forall_fst_le] at hg
  have hgv := hg.2 ⟨ℓ, v⟩ h; rw [← mk_smul_levelWord] at hgv
  exact ⟨hg.1, eq_of_heq (Sigma.mk.inj_iff.mp hgv).2⟩

theorem levelStabilizer_le_vertexStabilizer (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) : levelStabilizer G ℓ ≤ vertexStabilizer G v :=
  levelStabilizer_le_vertexStabilizer_of_le G le_rfl v

/-- The full level-$n$ stabilizer is normal in $\mathrm{Aut}(\mathcal{T}_X)$. -/
instance instNormalLevelStabilizerTop (n : ℕ) :
    (levelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n).Normal := by
  rw [levelStabilizer_top_eq_ker]; infer_instance

/-- Every level-$n$ stabilizer $\mathrm{St}_G(n)$ is normal inside $G$. -/
instance instNormalLevelStabilizerSubgroupOf (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    ((levelStabilizer G n).subgroupOf G).Normal := by
  rw [levelStabilizer_eq_inf_top, Subgroup.inf_subgroupOf_left]; infer_instance

/-- Trivial intersection of level stabilizers: $\bigcap_{n \in \mathbb{N}} \mathrm{St}_G(n) =
\{1\}$. -/
theorem iInf_levelStabilizer_eq_bot (G : Subgroup (SeqTreeAut X)) :
    (⨅ n : ℕ, levelStabilizer G n) = ⊥ := by
  rw [eq_bot_iff]; intro g hg; rw [Subgroup.mem_bot]
  exact ext fun v ↦
    (mem_levelStabilizer_iff_forall_fst_le.mp (Subgroup.mem_iInf.mp hg v.1)).2 v le_rfl

/-- Section decomposition of level stabilizers at depth $k + m$. -/
theorem mem_levelStabilizer_top_add_iff (k m : ℕ) (g : SeqTreeAut X) :
    g ∈ levelStabilizer (⊤ : Subgroup (SeqTreeAut X)) (k + m) ↔
      g ∈ levelStabilizer ⊤ k ∧
        ∀ v : LevelWord X k, g.restrict v ∈ levelStabilizer ⊤ m := by
  simp only [mem_levelStabilizer_iff_forall_fst_le, Subgroup.mem_top, true_and]
  refine ⟨fun h ↦ ⟨fun u hu ↦ h u (by omega), fun v w hw ↦ ?_⟩, fun ⟨hk, hm⟩ u hu ↦ ?_⟩
  · have hvw := h (SeqTreeWord.append v w) (by rw [SeqTreeWord.fst_append]; omega)
    have hgv : g • v = v := by
      have hgw := h ⟨k, v⟩ (by simp); rw [← mk_smul_levelWord] at hgw
      exact eq_of_heq (Sigma.mk.inj_iff.mp hgw).2
    rw [apply_append, hgv] at hvw; exact SeqTreeWord.append_right_injective v hvw
  · by_cases huk : u.1 ≤ k
    · exact hk u huk
    · have hku : k ≤ u.1 := Nat.le_of_not_ge huk
      let v : LevelWord X k := u.takeLevel hku
      have hgv : g • v = v := by
        have hgw := hk ⟨k, v⟩ le_rfl; rw [← mk_smul_levelWord] at hgw
        exact eq_of_heq (Sigma.mk.inj_iff.mp hgw).2
      conv_lhs => rw [← SeqTreeWord.append_takeLevel_drop u hku]
      rw [apply_append, hgv, hm v (u.drop k) (by rw [SeqTreeWord.fst_drop]; omega),
        SeqTreeWord.append_takeLevel_drop u hku]

end Stabilizers

end SeqTreeAut

namespace SeqTruncatedTreeAut

/-- When every level alphabet $X_k$ is finite, `SeqTruncatedTreeAut X n` is finite. -/
instance instFinite {X : ℕ → Type*} [∀ k, Finite (X k)] (n : ℕ) :
    Finite (SeqTruncatedTreeAut X n) := Subtype.finite

end SeqTruncatedTreeAut

namespace SeqTreeAut

section FiniteIndexStabilizers

variable {X : ℕ → Type*}

/-- Finite-index instance for $\mathrm{St}_{\mathrm{Aut}(\mathcal{T}_X)}(n)$. -/
instance instFiniteIndexLevelStabilizerTop [∀ k, Finite (X k)] (n : ℕ) :
    (levelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n).FiniteIndex := by
  rw [levelStabilizer_top_eq_ker]; infer_instance

/-- Finite-index instance for $\mathrm{St}_G(n)$ inside $G$. -/
instance instFiniteIndexLevelStabilizerSubgroupOf [∀ k, Finite (X k)]
    (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    ((levelStabilizer G n).subgroupOf G).FiniteIndex := by
  rw [levelStabilizer_eq_inf_top, Subgroup.inf_subgroupOf_left]; infer_instance

/-- Over levelwise finite alphabets, $\mathrm{St}_G(n)$ has finite relative index in $G$. -/
theorem relIndex_levelStabilizer_ne_zero [∀ k, Finite (X k)] (G : Subgroup (SeqTreeAut X))
    (n : ℕ) : (levelStabilizer G n).relIndex G ≠ 0 := Subgroup.index_ne_zero

/-- Finite-index instance for $\mathrm{St}_{\mathrm{Aut}(\mathcal{T}_X)}(v)$. -/
instance instFiniteIndexVertexStabilizerTop [∀ k, Finite (X k)] {ℓ : ℕ} (v : LevelWord X ℓ) :
    (vertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) v).FiniteIndex :=
  Subgroup.finiteIndex_of_le (levelStabilizer_le_vertexStabilizer ⊤ v)

/-- Finite-index instance for $\mathrm{St}_G(v)$ inside $G$. -/
instance instFiniteIndexVertexStabilizerSubgroupOf [∀ k, Finite (X k)]
    (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    ((vertexStabilizer G v).subgroupOf G).FiniteIndex :=
  Subgroup.finiteIndex_of_le
    (Subgroup.subgroupOf_mono G (levelStabilizer_le_vertexStabilizer G v))

/-- Over levelwise finite alphabets, $\mathrm{St}_G(v)$ has finite relative index in $G$. -/
theorem relIndex_vertexStabilizer_ne_zero [∀ k, Finite (X k)] (G : Subgroup (SeqTreeAut X))
    {ℓ : ℕ} (v : LevelWord X ℓ) : (vertexStabilizer G v).relIndex G ≠ 0 := Subgroup.index_ne_zero

end FiniteIndexStabilizers

/-! ### 2. Canonical Rigid Lifts, Rigid Vertex Stabilizers, and Rigid Level Stabilizers -/

section RigidStabilizers

variable {X : ℕ → Type*}

/-- Word action of the canonical rigid lift $\iota_v(\gamma)$ on `SeqTreeWord X`. -/
@[expose] noncomputable def rigidLiftFun {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) (u : SeqTreeWord X) : SeqTreeWord X := by
  classical
  exact if (⟨d, v⟩ : SeqTreeWord X) ≤_pref u then SeqTreeWord.append v (γ (u.drop d)) else u

private lemma rigidLiftFun_append {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) (w : SeqTreeWord (SeqTreeShift X d)) :
    rigidLiftFun v γ (SeqTreeWord.append v w) = SeqTreeWord.append v (γ w) := by
  classical
  simp only [rigidLiftFun, SeqTreeWord.isPrefix_append v w, ↓reduceIte, SeqTreeWord.drop_append]

private lemma rigidLiftFun_of_not_isPrefix {d : ℕ} {v : LevelWord X d} {u : SeqTreeWord X}
    (hu : ¬ (⟨d, v⟩ : SeqTreeWord X) ≤_pref u) (γ : SeqTreeAut (SeqTreeShift X d)) :
    rigidLiftFun v γ u = u := by
  classical simp only [rigidLiftFun, hu, ↓reduceIte]

private lemma rigidLiftFun_one {d : ℕ} (v : LevelWord X d) (u : SeqTreeWord X) :
    rigidLiftFun v (1 : SeqTreeAut (SeqTreeShift X d)) u = u := by
  by_cases hv : (⟨d, v⟩ : SeqTreeWord X) ≤_pref u
  · obtain ⟨w, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hv
    rw [rigidLiftFun_append, one_apply]
  · exact rigidLiftFun_of_not_isPrefix hv 1

private lemma rigidLiftFun_mul {d : ℕ} (v : LevelWord X d)
    (γ₁ γ₂ : SeqTreeAut (SeqTreeShift X d)) (u : SeqTreeWord X) :
    rigidLiftFun v (γ₁ * γ₂) u = rigidLiftFun v γ₁ (rigidLiftFun v γ₂ u) := by
  by_cases hv : (⟨d, v⟩ : SeqTreeWord X) ≤_pref u
  · obtain ⟨w, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hv
    rw [rigidLiftFun_append, rigidLiftFun_append, rigidLiftFun_append, mul_apply]
  · rw [rigidLiftFun_of_not_isPrefix hv, rigidLiftFun_of_not_isPrefix hv,
      rigidLiftFun_of_not_isPrefix hv]

private lemma length_rigidLiftFun {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) (u : SeqTreeWord X) :
    (rigidLiftFun v γ u).1 = u.1 := by
  by_cases hv : (⟨d, v⟩ : SeqTreeWord X) ≤_pref u
  · obtain ⟨w, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hv
    rw [rigidLiftFun_append, SeqTreeWord.fst_append, SeqTreeWord.fst_append, γ.length_apply]
  · rw [rigidLiftFun_of_not_isPrefix hv]

private lemma isPrefix_rigidLiftFun {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) {u₁ u₂ : SeqTreeWord X} (hu : u₁ ≤_pref u₂) :
    rigidLiftFun v γ u₁ ≤_pref rigidLiftFun v γ u₂ := by
  by_cases hv₁ : (⟨d, v⟩ : SeqTreeWord X) ≤_pref u₁
  · obtain ⟨w₁, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hv₁
    obtain ⟨w₂, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp
      ((SeqTreeWord.isPrefix_append v w₁).trans hu)
    rw [rigidLiftFun_append, rigidLiftFun_append, SeqTreeWord.append_isPrefix_append_iff]
    exact γ.isPrefix_apply ((SeqTreeWord.append_isPrefix_append_iff v).mp hu)
  · by_cases hv₂ : (⟨d, v⟩ : SeqTreeWord X) ≤_pref u₂
    · obtain ⟨w₂, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hv₂
      rw [rigidLiftFun_of_not_isPrefix hv₁, rigidLiftFun_append]
      have hlen : u₁.1 ≤ d := by
        by_contra hlt; apply hv₁
        have hdu₁ : d ≤ u₁.1 := Nat.le_of_not_ge hlt
        refine ⟨hdu₁, fun i ↦ ?_⟩
        have hi₁ := lt_of_lt_of_le i.isLt hdu₁
        exact (SeqTreeWord.append_snd_lt v w₂ (lt_of_lt_of_le hi₁ hu.fst_le) i.isLt).symm.trans
          (hu.2 ⟨i.val, hi₁⟩).symm
      have hu₁ : u₁ ≤_pref (⟨d, v⟩ : SeqTreeWord X) := ⟨hlen, fun i ↦
        (hu.2 i).trans (SeqTreeWord.append_snd_lt v w₂
          (lt_of_lt_of_le i.isLt hu.fst_le) (lt_of_lt_of_le i.isLt hlen))⟩
      exact hu₁.trans (SeqTreeWord.isPrefix_append v (γ w₂))
    · rwa [rigidLiftFun_of_not_isPrefix hv₁, rigidLiftFun_of_not_isPrefix hv₂]

/-- Permutation of `SeqTreeWord X` induced by the canonical rigid lift $\iota_v(\gamma)$. -/
@[expose] noncomputable def rigidLiftPerm {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) : Equiv.Perm (SeqTreeWord X) where
  toFun := rigidLiftFun v γ
  invFun := rigidLiftFun v γ⁻¹
  left_inv u := by rw [← rigidLiftFun_mul, inv_mul_cancel, rigidLiftFun_one]
  right_inv u := by rw [← rigidLiftFun_mul, mul_inv_cancel, rigidLiftFun_one]

/-- Canonical rigid lift homomorphism $\iota_v : \mathrm{Aut}(\mathcal{T}_{X^{[d]}}) \to
\mathrm{Aut}(\mathcal{T}_X)$ mapping $v w \mapsto v\,\gamma(w)$ and fixing words without prefix
$\langle d, v \rangle$. -/
@[expose] noncomputable def rigidLift {d : ℕ} (v : LevelWord X d) :
    SeqTreeAut (SeqTreeShift X d) →* SeqTreeAut X where
  toFun γ := ⟨rigidLiftPerm v γ, by exact length_rigidLiftFun v γ,
    by exact fun {_ _} hu ↦ isPrefix_rigidLiftFun v γ hu⟩
  map_one' := by exact ext (rigidLiftFun_one v)
  map_mul' γ₁ γ₂ := by exact ext (rigidLiftFun_mul v γ₁ γ₂)

@[grind =]
theorem rigidLift_append_word {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) (w : SeqTreeWord (SeqTreeShift X d)) :
    rigidLift v γ (SeqTreeWord.append v w) = SeqTreeWord.append v (γ w) :=
  rigidLiftFun_append v γ w

theorem rigidLift_of_not_isPrefix {d : ℕ} {v : LevelWord X d} {u : SeqTreeWord X}
    (hu : ¬ (⟨d, v⟩ : SeqTreeWord X) ≤_pref u) (γ : SeqTreeAut (SeqTreeShift X d)) :
    rigidLift v γ u = u := rigidLiftFun_of_not_isPrefix hu γ

@[simp, grind =]
theorem rigidLift_apply_self {d : ℕ} (v : LevelWord X d) (γ : SeqTreeAut (SeqTreeShift X d)) :
    rigidLift v γ ⟨d, v⟩ = ⟨d, v⟩ := by simpa using rigidLift_append_word v γ SeqTreeWord.nil

@[simp, grind =]
theorem smul_rigidLift_eq {d : ℕ} (v : LevelWord X d) (γ : SeqTreeAut (SeqTreeShift X d))
    (u : LevelWord X d) : rigidLift v γ • u = u := by
  have hword : rigidLift v γ ⟨d, u⟩ = ⟨d, u⟩ := by
    by_cases huv : u = v
    · subst huv; exact rigidLift_apply_self u γ
    · exact rigidLift_of_not_isPrefix
        (fun hp ↦ huv (seqTreeWord_isPrefix_levelWord_iff.mp hp).symm) γ
  rw [← mk_smul_levelWord] at hword
  exact eq_of_heq (Sigma.mk.inj_iff.mp hword).2

theorem smul_rigidLift_self {d : ℕ} (v : LevelWord X d) (γ : SeqTreeAut (SeqTreeShift X d)) :
    rigidLift v γ • v = v := smul_rigidLift_eq v γ v

@[simp, grind =]
theorem levelHom_rigidLift {d : ℕ} (v : LevelWord X d) (γ : SeqTreeAut (SeqTreeShift X d)) :
    levelHom d (rigidLift v γ) = 1 := Equiv.ext (smul_rigidLift_eq v γ)

@[simp, grind =]
theorem truncHom_rigidLift {d : ℕ} (v : LevelWord X d) (γ : SeqTreeAut (SeqTreeShift X d)) :
    truncHom d (rigidLift v γ) = 1 := by
  refine SeqTruncatedTreeAut.ext fun k u ↦ ?_
  have hword : rigidLift v γ ⟨k.val, u⟩ = ⟨k.val, u⟩ := by
    by_cases hp : (⟨d, v⟩ : SeqTreeWord X) ≤_pref ⟨k.val, u⟩
    · rw [← seqTreeWord_eq_of_isPrefix_of_fst_eq hp
        (Nat.le_antisymm (Nat.le_of_lt_succ k.isLt) hp.fst_le).symm]
      exact rigidLift_apply_self v γ
    · exact rigidLift_of_not_isPrefix hp γ
  rw [← mk_levelHom] at hword
  simpa [levelHom_truncHom] using eq_of_heq (Sigma.mk.inj_iff.mp hword).2

/-- Section recovery identity $\iota_v(\gamma)|_v = \gamma$. -/
@[simp, grind =]
theorem restrict_rigidLift_self {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) : (rigidLift v γ).restrict v = γ :=
  ((eq_restrict_iff (rigidLift v γ) v).mpr fun w ↦ by
    rw [rigidLift_append_word, smul_rigidLift_self]).symm

/-- Off $v$, every level-$d$ section of $\iota_v(\gamma)$ is $1$. -/
theorem restrict_rigidLift_of_ne {d : ℕ} {u v : LevelWord X d} (hne : u ≠ v)
    (γ : SeqTreeAut (SeqTreeShift X d)) : (rigidLift v γ).restrict u = 1 := by
  refine ((eq_restrict_iff (rigidLift v γ) u).mpr fun w ↦ ?_).symm
  have hnot : ¬ (⟨d, v⟩ : SeqTreeWord X) ≤_pref SeqTreeWord.append u w := fun hp ↦ hne <|
    (SeqTreeWord.takeLevel_append u w).symm.trans (funext fun i ↦ (hp.2 i).symm)
  rw [rigidLift_of_not_isPrefix hnot, smul_rigidLift_eq, one_apply]

/-- For every $v \in X^d$, $\iota_v$ is injective. -/
theorem rigidLift_injective {d : ℕ} (v : LevelWord X d) :
    Function.Injective (rigidLift (X := X) v) :=
  fun _ _ heq ↦ by simpa using congrArg (fun f : SeqTreeAut X ↦ f.restrict v) heq

/-- At the root `LevelWord.nil`, $\iota_{\emptyset}$ coincides with `shiftZeroMulEquiv`. -/
theorem rigidLift_nil :
    rigidLift (LevelWord.nil : LevelWord X 0) = shiftZeroMulEquiv.toMonoidHom :=
  MonoidHom.ext fun γ ↦ by
    have h := shiftZeroMulEquiv_restrict_nil (rigidLift (LevelWord.nil : LevelWord X 0) γ)
    rw [restrict_rigidLift_self] at h
    exact h.symm

@[simp, grind =]
theorem rigidLift_nil_apply (γ : SeqTreeAut (SeqTreeShift X 0)) :
    rigidLift (LevelWord.nil : LevelWord X 0) γ = shiftZeroMulEquiv γ :=
  DFunLike.congr_fun rigidLift_nil γ

private lemma seqTreeWord_isPrefix_append_append {ℓ d : ℕ} (v : LevelWord X ℓ)
    (u : LevelWord (SeqTreeShift X ℓ) d)
    (w : SeqTreeWord (SeqTreeShift (SeqTreeShift X ℓ) d)) :
    (⟨ℓ + d, LevelWord.append v u⟩ : SeqTreeWord X) ≤_pref
      SeqTreeWord.append v (SeqTreeWord.append u w) := by
  refine ⟨by rw [SeqTreeWord.fst_append, SeqTreeWord.fst_append]; dsimp only; omega, fun i ↦ ?_⟩
  by_cases hi : i.val < ℓ
  · have hi' : i = Fin.castAdd d ⟨i.val, hi⟩ := rfl
    dsimp only
    rw [hi', LevelWord.append_castAdd]
    exact (SeqTreeWord.append_snd_lt v (SeqTreeWord.append u w) _ hi).symm
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
    have hmd : m < d := by have hi_lt := i.isLt; dsimp only at hi_lt; omega
    have hm_lt : ℓ + m < (SeqTreeWord.append v (SeqTreeWord.append u w)).1 := by
      rw [SeqTreeWord.fst_append, SeqTreeWord.fst_append]; omega
    have h1 := SeqTreeWord.append_snd_add v (SeqTreeWord.append u w) m hm_lt
    have h2 := SeqTreeWord.append_snd_lt u w (by rw [SeqTreeWord.fst_append]; omega) hmd
    rcases i with ⟨i, hi_lt⟩; dsimp only at hm; subst hm
    exact (LevelWord.append_natAdd v u ⟨m, hmd⟩).trans (h1.trans h2).symm

theorem rigidLift_comp_shiftAddMulEquiv {ℓ d : ℕ} (v : LevelWord X ℓ)
    (u : LevelWord (SeqTreeShift X ℓ) d) :
    (rigidLift (LevelWord.append v u)).comp (shiftAddMulEquiv ℓ d).toMonoidHom =
      (rigidLift v).comp (rigidLift u) := by
  refine MonoidHom.ext fun γ ↦ ext fun z ↦ ?_
  let g : SeqTreeAut X := rigidLift v (rigidLift u γ)
  have hrest : g.restrict (LevelWord.append v u) = shiftAddMulEquiv ℓ d γ := by
    simp [g, restrict_append]
  have hsmul : g • LevelWord.append v u = LevelWord.append v u := by
    simp [g, smul_levelWord_append]
  by_cases hvu : (⟨ℓ + d, LevelWord.append v u⟩ : SeqTreeWord X) ≤_pref z
  · obtain ⟨w, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hvu
    change rigidLift (LevelWord.append v u) (shiftAddMulEquiv ℓ d γ)
      (SeqTreeWord.append (LevelWord.append v u) w) =
      g (SeqTreeWord.append (LevelWord.append v u) w)
    rw [rigidLift_append_word, apply_append, hsmul, hrest]
  · change rigidLift (LevelWord.append v u) (shiftAddMulEquiv ℓ d γ) z = g z
    rw [rigidLift_of_not_isPrefix hvu]
    by_cases hv : (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref z
    · obtain ⟨t, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hv
      have hu : ¬ (⟨d, u⟩ : SeqTreeWord (SeqTreeShift X ℓ)) ≤_pref t := fun hpt ↦ hvu <| by
        obtain ⟨w, hw⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hpt
        have hw' : t = SeqTreeWord.append u w := hw
        rw [hw']; exact seqTreeWord_isPrefix_append_append v u w
      change SeqTreeWord.append v t = rigidLift v (rigidLift u γ) (SeqTreeWord.append v t)
      rw [rigidLift_append_word, rigidLift_of_not_isPrefix hu]
    · exact (rigidLift_of_not_isPrefix hv (rigidLift u γ)).symm

/-- Functoriality of rigid lifts along `LevelWord.append`:
$\iota_{v u} = \iota_v \circ \iota_u \circ \mathrm{shiftAdd}_{ℓ,d}^{-1}$. -/
theorem rigidLift_append {ℓ d : ℕ} (v : LevelWord X ℓ) (u : LevelWord (SeqTreeShift X ℓ) d) :
    rigidLift (LevelWord.append v u) =
      (rigidLift v).comp ((rigidLift u).comp (shiftAddMulEquiv ℓ d).symm.toMonoidHom) :=
  MonoidHom.ext fun γ ↦ by
    simpa using DFunLike.congr_fun (rigidLift_comp_shiftAddMulEquiv v u)
      ((shiftAddMulEquiv ℓ d).symm γ)

@[simp, grind =]
theorem rigidLift_append_apply {ℓ d : ℕ} (v : LevelWord X ℓ) (u : LevelWord (SeqTreeShift X ℓ) d)
    (γ : SeqTreeAut (SeqTreeShift (SeqTreeShift X ℓ) d)) :
    rigidLift (LevelWord.append v u) (shiftAddMulEquiv ℓ d γ) = rigidLift v (rigidLift u γ) :=
  DFunLike.congr_fun (rigidLift_comp_shiftAddMulEquiv v u) γ

/-- Single-letter canonical rigid lift $\iota_x : \mathrm{Aut}(\mathcal{T}_{X^{[1]}}) \to
\mathrm{Aut}(\mathcal{T}_X)$ at $x \in X_0$. -/
@[expose]
noncomputable def rigidLiftLetter (x : X 0) : SeqTreeAut (SeqTreeShift X 1) →* SeqTreeAut X :=
  rigidLift (LevelWord.singletonEquiv x)

theorem rigidLiftLetter_def (x : X 0) :
    rigidLiftLetter (X := X) x = rigidLift (LevelWord.singletonEquiv x) := rfl

@[grind =]
theorem rigidLiftLetter_cons (x : X 0) (γ : SeqTreeAut (SeqTreeShift X 1))
    (w : SeqTreeWord (SeqTreeShift X 1)) :
    rigidLiftLetter x γ (SeqTreeWord.cons x w) = SeqTreeWord.cons x (γ w) := by
  rw [rigidLiftLetter_def, SeqTreeWord.cons_def, rigidLift_append_word, SeqTreeWord.cons_def]

@[simp, grind =]
theorem firstLevelPerm_rigidLiftLetter (x : X 0) (γ : SeqTreeAut (SeqTreeShift X 1)) :
    (rigidLiftLetter x γ).firstLevelPerm = 1 := by
  ext y
  have h := congrArg (fun p : Equiv.Perm (LevelWord X 1) ↦ p (LevelWord.singletonEquiv y))
    (levelHom_rigidLift (LevelWord.singletonEquiv x) γ)
  rw [levelHom_one_singletonEquiv, Equiv.Perm.one_apply] at h
  exact LevelWord.singletonEquiv.injective h

@[simp, grind =]
theorem restrictLetter_rigidLiftLetter_self (x : X 0) (γ : SeqTreeAut (SeqTreeShift X 1)) :
    (rigidLiftLetter x γ).restrictLetter x = γ :=
  restrict_rigidLift_self (LevelWord.singletonEquiv x) γ

theorem restrictLetter_rigidLiftLetter_of_ne {x y : X 0} (hne : y ≠ x)
    (γ : SeqTreeAut (SeqTreeShift X 1)) : (rigidLiftLetter x γ).restrictLetter y = 1 :=
  restrict_rigidLift_of_ne (fun h ↦ hne (LevelWord.singletonEquiv.injective h)) γ

/-- Wreath representation of `rigidLiftLetter x γ` when `X 0` has decidable equality. -/
theorem rigidLiftLetter_eq_wreathMk [DecidableEq (X 0)] (x : X 0)
    (γ : SeqTreeAut (SeqTreeShift X 1)) :
    rigidLiftLetter x γ = wreathMk 1 (fun y ↦ if y = x then γ else 1) := by
  rw [← wreathMk_firstLevelPerm_restrictLetter (rigidLiftLetter x γ),
    firstLevelPerm_rigidLiftLetter]
  congr 1; funext y; split_ifs with hy
  · subst hy; exact restrictLetter_rigidLiftLetter_self y γ
  · exact restrictLetter_rigidLiftLetter_of_ne hy γ

private theorem apply_self_of_forall_not_isPrefix {g : SeqTreeAut X} {ℓ : ℕ} {v : LevelWord X ℓ}
    (hg : ∀ u : SeqTreeWord X, ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref u → g u = u) : g • v = v := by
  have hword : g ⟨ℓ, v⟩ = ⟨ℓ, v⟩ := by
    by_contra hne
    have hinv_ne : g⁻¹ ⟨ℓ, v⟩ ≠ ⟨ℓ, v⟩ := fun h ↦ hne (by simpa using (congrArg g h).symm)
    have hnot_pref : ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref g⁻¹ ⟨ℓ, v⟩ := fun hp ↦
      hinv_ne (seqTreeWord_eq_of_isPrefix_of_fst_eq hp (g⁻¹.length_apply ⟨ℓ, v⟩).symm).symm
    exact hinv_ne (by simpa using (hg (g⁻¹ ⟨ℓ, v⟩) hnot_pref).symm)
  rw [← mk_smul_levelWord] at hword; exact eq_of_heq (Sigma.mk.inj_iff.mp hword).2

/-- Rigid vertex stabilizer $\mathrm{Rist}_G(v) := \{g \in G \mid \forall u \in \mathcal{T}_X,\;
\langle \ell, v \rangle \not\le_{\mathrm{pref}} u \implies g(u) = u\}$. -/
@[expose] def rigidVertexStabilizer (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    Subgroup (SeqTreeAut X) where
  carrier := {g | g ∈ G ∧ ∀ u : SeqTreeWord X, ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref u → g u = u}
  one_mem' := ⟨G.one_mem, fun u _ ↦ one_apply u⟩
  mul_mem' {g₁ g₂} hg₁ hg₂ := ⟨G.mul_mem hg₁.1 hg₂.1, fun u hu ↦ by
    rw [mul_apply, hg₂.2 u hu, hg₁.2 u hu]⟩
  inv_mem' {g} hg := ⟨G.inv_mem hg.1, fun u hu ↦ by
    have hv : g ⟨ℓ, v⟩ = ⟨ℓ, v⟩ := by
      rw [← mk_smul_levelWord]
      exact congrArg (Sigma.mk ℓ) (apply_self_of_forall_not_isPrefix hg.2)
    have hnot : ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref g⁻¹ u :=
      fun hp ↦ hu (by simpa [hv] using g.isPrefix_apply hp)
    exact ((apply_inv_self g u).symm.trans (hg.2 (g⁻¹ u) hnot)).symm⟩

/-- Definitional unfolding of `SeqTreeAut.rigidVertexStabilizer G v`. -/
theorem rigidVertexStabilizer_def (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    (rigidVertexStabilizer G v : Set (SeqTreeAut X)) =
      {g | g ∈ G ∧ ∀ u : SeqTreeWord X, ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref u → g u = u} := rfl

@[simp, grind =]
theorem mem_rigidVertexStabilizer_iff {G : Subgroup (SeqTreeAut X)} {ℓ : ℕ} {v : LevelWord X ℓ}
    {g : SeqTreeAut X} :
    g ∈ rigidVertexStabilizer G v ↔
      g ∈ G ∧ ∀ u : SeqTreeWord X, ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref u → g u = u := Iff.rfl

@[grind =]
theorem mem_rigidVertexStabilizer_top_iff {ℓ : ℕ} {v : LevelWord X ℓ} {g : SeqTreeAut X} :
    g ∈ rigidVertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) v ↔
      ∀ u : SeqTreeWord X, ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref u → g u = u := by simp

theorem rigidVertexStabilizer_le_vertexStabilizer (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) : rigidVertexStabilizer G v ≤ vertexStabilizer G v :=
  fun _ hg ↦ ⟨hg.1, apply_self_of_forall_not_isPrefix hg.2⟩

theorem rigidVertexStabilizer_le_levelStabilizer (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) : rigidVertexStabilizer G v ≤ levelStabilizer G ℓ := by
  intro g hg; rw [mem_levelStabilizer_iff_forall_fst_le]
  refine ⟨hg.1, fun u hu ↦ ?_⟩
  by_cases hp : (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref u
  · have hu_eq := (seqTreeWord_eq_of_isPrefix_of_fst_eq hp (le_antisymm hp.fst_le hu)).symm
    subst hu_eq
    have hsmul := (rigidVertexStabilizer_le_vertexStabilizer G v hg).2
    rw [← mk_smul_levelWord, hsmul]
  · exact hg.2 u hp

theorem rigidVertexStabilizer_le (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    rigidVertexStabilizer G v ≤ G := fun _ hg ↦ hg.1

theorem rigidVertexStabilizer_eq_inf_top (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) : rigidVertexStabilizer G v = G ⊓ rigidVertexStabilizer ⊤ v := by
  ext g; simp

theorem rigidVertexStabilizer_mono {G H : Subgroup (SeqTreeAut X)} (hGH : G ≤ H) {ℓ : ℕ}
    (v : LevelWord X ℓ) : rigidVertexStabilizer G v ≤ rigidVertexStabilizer H v :=
  fun _ hg ↦ ⟨hGH hg.1, hg.2⟩

@[simp, grind =]
theorem rigidVertexStabilizer_nil (G : Subgroup (SeqTreeAut X)) (v : LevelWord X 0) :
    rigidVertexStabilizer G v = G := by
  ext g; refine ⟨fun h ↦ h.1, fun hg ↦ ⟨hg, fun u hu ↦ False.elim (hu ?_)⟩⟩
  have hnil : (⟨0, v⟩ : SeqTreeWord X) = SeqTreeWord.nil :=
    SeqTreeWord.eq_nil_iff_fst_eq_zero.mpr rfl
  exact hnil ▸ SeqTreeWord.nil_isPrefix u

/-- Characterization of `rigidVertexStabilizer G v` via `levelStabilizer` and off-vertex sections.
-/
theorem mem_rigidVertexStabilizer_iff_restrict {G : Subgroup (SeqTreeAut X)} {ℓ : ℕ}
    {v : LevelWord X ℓ} {g : SeqTreeAut X} :
    g ∈ rigidVertexStabilizer G v ↔
      g ∈ levelStabilizer G ℓ ∧ ∀ u : LevelWord X ℓ, u ≠ v → g.restrict u = 1 := by
  refine ⟨fun hg ↦ ⟨rigidVertexStabilizer_le_levelStabilizer G v hg, fun u huv ↦ ?_⟩,
    fun ⟨hg_lvl, hrest⟩ ↦ ⟨hg_lvl.1, fun z hz ↦ ?_⟩⟩
  · refine ((eq_restrict_iff g u).mpr fun w ↦ ?_).symm
    have hnot_uw : ¬ (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref SeqTreeWord.append u w := fun hp ↦ huv <|
      (SeqTreeWord.takeLevel_append u w).symm.trans (funext fun i ↦ (hp.2 i).symm)
    have hgu := (levelStabilizer_le_vertexStabilizer G u
      (rigidVertexStabilizer_le_levelStabilizer G v hg)).2
    rw [hg.2 (SeqTreeWord.append u w) hnot_uw, hgu, one_apply]
  · by_cases hle : z.1 ≤ ℓ
    · exact (mem_levelStabilizer_iff_forall_fst_le.mp hg_lvl).2 z hle
    · have hℓz : ℓ ≤ z.1 := Nat.le_of_not_ge hle
      let u : LevelWord X ℓ := z.takeLevel hℓz
      have huv : u ≠ v := fun huv_eq ↦ hz <| by
        rw [← SeqTreeWord.append_takeLevel_drop z hℓz]
        change (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref SeqTreeWord.append u (z.drop ℓ)
        rw [← huv_eq]; exact SeqTreeWord.isPrefix_append u (z.drop ℓ)
      have hgu := (levelStabilizer_le_vertexStabilizer G u hg_lvl).2
      conv_lhs => rw [← SeqTreeWord.append_takeLevel_drop z hℓz]
      change g (SeqTreeWord.append u (z.drop ℓ)) = z
      rw [apply_append, hgu, hrest u huv, one_apply, SeqTreeWord.append_takeLevel_drop]

theorem rigidLift_mem_rigidVertexStabilizer_top {d : ℕ} (v : LevelWord X d)
    (γ : SeqTreeAut (SeqTreeShift X d)) : rigidLift v γ ∈ rigidVertexStabilizer ⊤ v :=
  ⟨Subgroup.mem_top _, fun _ hu ↦ rigidLift_of_not_isPrefix hu γ⟩

theorem eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top {ℓ : ℕ} {v : LevelWord X ℓ}
    {g : SeqTreeAut X} (hg : g ∈ rigidVertexStabilizer ⊤ v) : g = rigidLift v (g.restrict v) := by
  have hgv := (rigidVertexStabilizer_le_vertexStabilizer ⊤ v hg).2
  ext1 u
  by_cases hv : (⟨ℓ, v⟩ : SeqTreeWord X) ≤_pref u
  · obtain ⟨w, rfl⟩ := SeqTreeWord.isPrefix_iff_exists_append.mp hv
    rw [apply_append, hgv, rigidLift_append_word]
  · rw [hg.2 u hv, rigidLift_of_not_isPrefix hv]

/-- The image of $\iota_v$ is $\mathrm{Rist}_{\mathrm{Aut}(\mathcal{T}_X)}(v)$. -/
@[simp, grind =]
theorem range_rigidLift {d : ℕ} (v : LevelWord X d) :
    (rigidLift v).range = rigidVertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) v := by
  ext g
  refine ⟨fun ⟨γ, hγ⟩ ↦ hγ ▸ rigidLift_mem_rigidVertexStabilizer_top v γ, fun hg ↦
    ⟨g.restrict v, (eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top hg).symm⟩⟩

theorem mem_rigidVertexStabilizer_apply_iff {G : Subgroup (SeqTreeAut X)} {h : SeqTreeAut X}
    (hh : h ∈ G) {ℓ : ℕ} (v : LevelWord X ℓ) {g : SeqTreeAut X} :
    g ∈ rigidVertexStabilizer G (h • v) ↔ h⁻¹ * g * h ∈ rigidVertexStabilizer G v := by
  refine ⟨fun ⟨hgG, hgv⟩ ↦ ⟨G.mul_mem (G.mul_mem (G.inv_mem hh) hgG) hh, fun u hu ↦ ?_⟩,
    fun ⟨hconjG, hconjv⟩ ↦ ⟨?_, fun z hz ↦ ?_⟩⟩
  · rw [mul_apply, mul_apply, hgv (h u)
      (fun hp ↦ hu (by rw [mk_smul_levelWord] at hp; exact h.prefix_iff.mp hp)), inv_apply_self]
  · exact (show g = h * (h⁻¹ * g * h) * h⁻¹ by simp [mul_assoc]) ▸
      G.mul_mem (G.mul_mem hh hconjG) (G.inv_mem hh)
  · have hfix := hconjv (h⁻¹ z) (fun hp ↦ hz <| by
      have hp' := h.isPrefix_apply hp; rwa [← mk_smul_levelWord, apply_inv_self] at hp')
    rw [mul_apply, mul_apply, apply_inv_self] at hfix; exact h⁻¹.injective hfix

/-- Conjugation equivariance $\mathrm{Rist}_G(h \cdot v) = h\,\mathrm{Rist}_G(v)\,h^{-1}$. -/
theorem rigidVertexStabilizer_apply_eq_map_conj {G : Subgroup (SeqTreeAut X)} {h : SeqTreeAut X}
    (hh : h ∈ G) {ℓ : ℕ} (v : LevelWord X ℓ) :
    rigidVertexStabilizer G (h • v) =
      (rigidVertexStabilizer G v).map (MulAut.conj h).toMonoidHom := by
  ext g; rw [mem_rigidVertexStabilizer_apply_iff hh, Subgroup.mem_map]
  exact ⟨fun hg ↦ ⟨h⁻¹ * g * h, hg, by simp [MulAut.conj_apply, mul_assoc]⟩,
    fun ⟨k, hk, hkg⟩ ↦ by subst hkg; simpa [MulAut.conj_apply, mul_assoc] using hk⟩

theorem rigidVertexStabilizer_top_apply (h : SeqTreeAut X) {ℓ : ℕ} (v : LevelWord X ℓ) :
    rigidVertexStabilizer (⊤ : Subgroup (SeqTreeAut X)) (h • v) =
      (rigidVertexStabilizer ⊤ v).map (MulAut.conj h).toMonoidHom :=
  rigidVertexStabilizer_apply_eq_map_conj (Subgroup.mem_top h) v

/-- Rigid section subgroup $S_G(v) := \{g|_v \mid g \in \mathrm{Rist}_G(v)\} \le
\mathrm{Aut}(\mathcal{T}_{X^{[\ell]}})$. -/
@[expose] def rigidSectionSubgroup (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    Subgroup (SeqTreeAut (SeqTreeShift X ℓ)) :=
  ((vertexStabilizerRestrictHom v).comp
    (Subgroup.inclusion
      ((rigidVertexStabilizer_le_vertexStabilizer G v).trans
        (vertexStabilizer_mono le_top v)))).range

@[simp, grind =]
theorem mem_rigidSectionSubgroup_iff {G : Subgroup (SeqTreeAut X)} {ℓ : ℕ} {v : LevelWord X ℓ}
    {γ : SeqTreeAut (SeqTreeShift X ℓ)} :
    γ ∈ rigidSectionSubgroup G v ↔ ∃ g ∈ rigidVertexStabilizer G v, g.restrict v = γ :=
  ⟨fun ⟨⟨g, hg⟩, hgh⟩ ↦ ⟨g, hg, hgh⟩, fun ⟨g, hg, hgh⟩ ↦ ⟨⟨g, hg⟩, hgh⟩⟩

theorem rigidSectionSubgroup_eq_comap (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    rigidSectionSubgroup G v = G.comap (rigidLift v) := by
  ext γ; rw [mem_rigidSectionSubgroup_iff, Subgroup.mem_comap]
  refine ⟨?_, fun hγ ↦ ⟨rigidLift v γ, ⟨hγ, fun _ hu ↦ rigidLift_of_not_isPrefix hu γ⟩,
    restrict_rigidLift_self v γ⟩⟩
  rintro ⟨g, hg, rfl⟩
  exact eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top ⟨Subgroup.mem_top g, hg.2⟩ ▸ hg.1

/-- Canonical group isomorphism $\mathrm{Rist}_G(v) \xrightarrow{\sim} S_G(v)$. -/
@[expose] noncomputable def rigidVertexStabilizerMulEquiv (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) : rigidVertexStabilizer G v ≃* rigidSectionSubgroup G v where
  toFun g := ⟨g.val.restrict v, mem_rigidSectionSubgroup_iff.mpr ⟨g.val, g.property, rfl⟩⟩
  invFun γ := ⟨rigidLift v γ.val,
    Subgroup.mem_comap.mp ((SetLike.ext_iff.mp
        (rigidSectionSubgroup_eq_comap G v) γ.val).mp γ.property),
    fun _ hu ↦ rigidLift_of_not_isPrefix hu γ.val⟩
  left_inv g := Subtype.ext
    (eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top ⟨Subgroup.mem_top _, g.property.2⟩).symm
  right_inv γ := Subtype.ext (restrict_rigidLift_self v γ.val)
  map_mul' g₁ g₂ := Subtype.ext <| by
    have hg₂ := (rigidVertexStabilizer_le_vertexStabilizer G v g₂.property).2
    change (g₁.val * g₂.val).restrict v = g₁.val.restrict v * g₂.val.restrict v
    rw [restrict_mul, hg₂]

@[simp, grind =]
theorem rigidVertexStabilizerMulEquiv_apply_coe (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) (g : rigidVertexStabilizer G v) :
    ((rigidVertexStabilizerMulEquiv G v g : rigidSectionSubgroup G v) :
      SeqTreeAut (SeqTreeShift X ℓ)) = g.val.restrict v := rfl

@[simp, grind =]
theorem rigidVertexStabilizerMulEquiv_symm_apply_coe (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ}
    (v : LevelWord X ℓ) (γ : rigidSectionSubgroup G v) :
    ((rigidVertexStabilizerMulEquiv G v).symm γ : SeqTreeAut X) = rigidLift v γ.val := rfl

/-- Rigid level-$n$ stabilizer $\mathrm{RiSt}_G(n) := \langle \bigcup_{v \in X^n}
\mathrm{Rist}_G(v) \rangle \le \mathrm{Aut}(\mathcal{T}_X)$. -/
@[expose]
def rigidLevelStabilizer (G : Subgroup (SeqTreeAut X)) (n : ℕ) : Subgroup (SeqTreeAut X) :=
  ⨆ v : LevelWord X n, rigidVertexStabilizer G v

theorem rigidLevelStabilizer_def (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    rigidLevelStabilizer G n = ⨆ v : LevelWord X n, rigidVertexStabilizer G v := rfl

/-- Inclusion $\mathrm{RiSt}_G(n) \le \mathrm{St}_G(n)$. -/
theorem rigidLevelStabilizer_le_levelStabilizer (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    rigidLevelStabilizer G n ≤ levelStabilizer G n :=
  iSup_le fun v ↦ rigidVertexStabilizer_le_levelStabilizer G v

theorem rigidLevelStabilizer_le (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    rigidLevelStabilizer G n ≤ G :=
  (rigidLevelStabilizer_le_levelStabilizer G n).trans (levelStabilizer_le G n)

theorem rigidLevelStabilizer_mono {G H : Subgroup (SeqTreeAut X)} (hGH : G ≤ H) (n : ℕ) :
    rigidLevelStabilizer G n ≤ rigidLevelStabilizer H n :=
  iSup_le fun v ↦ (rigidVertexStabilizer_mono hGH v).trans (le_iSup _ v)

@[simp, grind =]
theorem rigidLevelStabilizer_zero (G : Subgroup (SeqTreeAut X)) : rigidLevelStabilizer G 0 = G :=
  le_antisymm (rigidLevelStabilizer_le G 0) <|
    (rigidVertexStabilizer_nil G LevelWord.nil).symm.trans_le
      (le_iSup (fun v ↦ rigidVertexStabilizer G v) LevelWord.nil)

theorem rigidVertexStabilizer_le_rigidLevelStabilizer (G : Subgroup (SeqTreeAut X)) {n : ℕ}
    (v : LevelWord X n) : rigidVertexStabilizer G v ≤ rigidLevelStabilizer G n :=
  le_iSup (fun w ↦ rigidVertexStabilizer G w) v

theorem rigidLift_mem_rigidLevelStabilizer {G : Subgroup (SeqTreeAut X)} {n : ℕ}
    {v : LevelWord X n} {γ : SeqTreeAut (SeqTreeShift X n)} (hγ : rigidLift v γ ∈ G) :
    rigidLift v γ ∈ rigidLevelStabilizer G n :=
  rigidVertexStabilizer_le_rigidLevelStabilizer G v ⟨hγ, fun _ hu ↦ rigidLift_of_not_isPrefix hu γ⟩

theorem rigidLift_mem_rigidLevelStabilizer_of_mem_rigidSectionSubgroup
    {G : Subgroup (SeqTreeAut X)} {n : ℕ} {v : LevelWord X n}
    {γ : SeqTreeAut (SeqTreeShift X n)} (hγ : γ ∈ rigidSectionSubgroup G v) :
    rigidLift v γ ∈ rigidLevelStabilizer G n := by
  rw [rigidSectionSubgroup_eq_comap] at hγ; exact rigidLift_mem_rigidLevelStabilizer hγ

/-- For every subgroup $G$, $\mathrm{RiSt}_G(n)$ is normal inside $G$. -/
instance instNormalRigidLevelStabilizerSubgroupOf (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    ((rigidLevelStabilizer G n).subgroupOf G).Normal := by
  refine ⟨fun ⟨k, _⟩ hk_rist ⟨h, hh⟩ ↦ ?_⟩
  change h * k * h⁻¹ ∈ rigidLevelStabilizer G n
  refine (iSup_le fun v x hx ↦ ?_ : rigidLevelStabilizer G n ≤
      (rigidLevelStabilizer G n).comap (MulAut.conj h).toMonoidHom) hk_rist
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact rigidVertexStabilizer_le_rigidLevelStabilizer G (h • v)
    ((rigidVertexStabilizer_apply_eq_map_conj hh v).symm ▸ Subgroup.mem_map.mpr ⟨x, hx, rfl⟩)

/-- $\mathrm{RiSt}_{\mathrm{Aut}(\mathcal{T}_X)}(n)$ is normal in
$\mathrm{Aut}(\mathcal{T}_X)$. -/
instance instNormalRigidLevelStabilizerTop (n : ℕ) :
    (rigidLevelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n).Normal :=
  ⟨fun k hk h ↦ (instNormalRigidLevelStabilizerSubgroupOf ⊤ n).conj_mem
    ⟨k, Subgroup.mem_top k⟩ hk ⟨h, Subgroup.mem_top h⟩⟩

/-- Disjoint-subtree commutativity on prefix-incomparable subtrees. -/
theorem commute_of_mem_rigidVertexStabilizer_of_incomparable {G H : Subgroup (SeqTreeAut X)}
    {ℓ₁ ℓ₂ : ℕ} {v₁ : LevelWord X ℓ₁} {v₂ : LevelWord X ℓ₂}
    (h12 : ¬ (⟨ℓ₁, v₁⟩ : SeqTreeWord X) ≤_pref ⟨ℓ₂, v₂⟩)
    (h21 : ¬ (⟨ℓ₂, v₂⟩ : SeqTreeWord X) ≤_pref ⟨ℓ₁, v₁⟩)
    {g h : SeqTreeAut X}
    (hg : g ∈ rigidVertexStabilizer G v₁) (hh : h ∈ rigidVertexStabilizer H v₂) :
    Commute g h := by
  have hgv : g ⟨ℓ₁, v₁⟩ = ⟨ℓ₁, v₁⟩ :=
    mk_smul_levelWord g v₁ ▸
      congrArg (Sigma.mk ℓ₁) (rigidVertexStabilizer_le_vertexStabilizer G v₁ hg).2
  have hhw : h ⟨ℓ₂, v₂⟩ = ⟨ℓ₂, v₂⟩ :=
    mk_smul_levelWord h v₂ ▸
      congrArg (Sigma.mk ℓ₂) (rigidVertexStabilizer_le_vertexStabilizer H v₂ hh).2
  rw [commute_iff_eq]; ext1 z
  by_cases hvz : (⟨ℓ₁, v₁⟩ : SeqTreeWord X) ≤_pref z
  · have hwz := fun hw ↦ seqTreeWord_not_both_isPrefix_of_incomparable h12 h21 hvz hw
    have hwgz := fun hw ↦
      seqTreeWord_not_both_isPrefix_of_incomparable h12 h21 (hgv ▸ g.isPrefix_apply hvz) hw
    rw [mul_apply, mul_apply, hh.2 z hwz, hh.2 (g z) hwgz]
  · by_cases hwz : (⟨ℓ₂, v₂⟩ : SeqTreeWord X) ≤_pref z
    · have hvhz := fun hv ↦
        seqTreeWord_not_both_isPrefix_of_incomparable h12 h21 hv (hhw ▸ h.isPrefix_apply hwz)
      rw [mul_apply, mul_apply, hg.2 (h z) hvhz, hg.2 z hvz]
    · rw [mul_apply, mul_apply, hh.2 z hwz, hg.2 z hvz, hh.2 z hwz]

theorem commute_of_mem_rigidVertexStabilizer_of_ne {G H : Subgroup (SeqTreeAut X)} {ℓ : ℕ}
    {v₁ v₂ : LevelWord X ℓ} (hne : v₁ ≠ v₂) {g h : SeqTreeAut X}
    (hg : g ∈ rigidVertexStabilizer G v₁) (hh : h ∈ rigidVertexStabilizer H v₂) :
    Commute g h :=
  commute_of_mem_rigidVertexStabilizer_of_incomparable
    (fun hp ↦ hne (seqTreeWord_isPrefix_levelWord_iff.mp hp))
    (fun hp ↦ hne (seqTreeWord_isPrefix_levelWord_iff.mp hp).symm) hg hh

end RigidStabilizers

/-! ### 3. Inductive Level Transitivity, Branch Subgroups, and Witnesses -/

section BranchGroups

variable {X Y : ℕ → Type*}

/-- Subgroup $\{g|_v \mid g \in \mathrm{St}_G(v)\} \le \mathrm{Aut}(\mathcal{T}_{X^{[\ell]}})$.
-/
@[expose]
def vertexStabilizerSectionSubgroup (G : Subgroup (SeqTreeAut X)) {ℓ : ℕ} (v : LevelWord X ℓ) :
    Subgroup (SeqTreeAut (SeqTreeShift X ℓ)) :=
  ((vertexStabilizerRestrictHom v).comp
    (Subgroup.inclusion (vertexStabilizer_mono (le_top : G ≤ ⊤) v))).range

@[simp, grind =]
theorem mem_vertexStabilizerSectionSubgroup_iff {G : Subgroup (SeqTreeAut X)} {ℓ : ℕ}
    {v : LevelWord X ℓ} {γ : SeqTreeAut (SeqTreeShift X ℓ)} :
    γ ∈ vertexStabilizerSectionSubgroup G v ↔
      ∃ g ∈ vertexStabilizer G v, g.restrict v = γ :=
  ⟨fun ⟨⟨g, hg⟩, hgh⟩ ↦ ⟨g, hg, hgh⟩, fun ⟨g, hg, hgh⟩ ↦ ⟨⟨g, hg⟩, hgh⟩⟩

theorem rigidSectionSubgroup_le_vertexStabilizerSectionSubgroup (G : Subgroup (SeqTreeAut X))
    {ℓ : ℕ} (v : LevelWord X ℓ) :
    rigidSectionSubgroup G v ≤ vertexStabilizerSectionSubgroup G v := by
  rintro γ hγ; obtain ⟨g, hg, rfl⟩ := mem_rigidSectionSubgroup_iff.mp hγ
  exact mem_vertexStabilizerSectionSubgroup_iff.mpr
    ⟨g, rigidVertexStabilizer_le_vertexStabilizer G v hg, rfl⟩

/-- Inductive $(k \to k + m)$ level-transitivity criterion. -/
theorem actsTransitivelyOnLevel_add_iff {G : Subgroup (SeqTreeAut X)} {k m : ℕ}
    (hk : ActsTransitivelyOnLevel G k) (v : LevelWord X k) :
    ActsTransitivelyOnLevel G (k + m) ↔
      ActsTransitivelyOnLevel (vertexStabilizerSectionSubgroup G v) m := by
  refine ⟨fun hadd ↦ ⟨fun t₁ t₂ ↦ ?_⟩, fun hsec ↦ ⟨fun w₁ w₂ ↦ ?_⟩⟩
  · obtain ⟨⟨g, hgG⟩, hgu⟩ := hadd.exists_smul_eq (LevelWord.append v t₁) (LevelWord.append v t₂)
    have hsmul : LevelWord.append (g • v) (g.restrict v • t₁) = LevelWord.append v t₂ := by
      rw [← smul_levelWord_append]; exact hgu
    obtain ⟨hgv, hgt⟩ := levelWord_append_inj hsmul
    exact ⟨⟨g.restrict v, mem_vertexStabilizerSectionSubgroup_iff.mpr ⟨g, ⟨hgG, hgv⟩, rfl⟩⟩, hgt⟩
  · let u₁ : LevelWord X k := fun i ↦ w₁ (Fin.castAdd m i)
    let t₁ : LevelWord (SeqTreeShift X k) m := fun i ↦ w₁ (Fin.natAdd k i)
    let u₂ : LevelWord X k := fun i ↦ w₂ (Fin.castAdd m i)
    let t₂ : LevelWord (SeqTreeShift X k) m := fun i ↦ w₂ (Fin.natAdd k i)
    obtain ⟨⟨g₁, hg₁G⟩, hg₁u⟩ := hk.exists_smul_eq u₁ v
    obtain ⟨⟨g₂, hg₂G⟩, hg₂v⟩ := hk.exists_smul_eq v u₂
    obtain ⟨⟨_, hs_mem⟩, hst⟩ :=
      hsec.exists_smul_eq ((g₁.restrict u₁) • t₁) ((g₂.restrict v)⁻¹ • t₂)
    obtain ⟨s, ⟨hsG, hsv⟩, rfl⟩ := mem_vertexStabilizerSectionSubgroup_iff.mp hs_mem
    have hg₁u' : g₁ • u₁ = v := hg₁u
    have hg₂v' : g₂ • v = u₂ := hg₂v
    have hst' : s.restrict v • (g₁.restrict u₁ • t₁) = (g₂.restrict v)⁻¹ • t₂ := hst
    refine ⟨⟨g₂ * s * g₁, G.mul_mem (G.mul_mem hg₂G hsG) hg₁G⟩, ?_⟩
    change (g₂ * s * g₁) • w₁ = w₂
    rw [← LevelWord.append_castAdd_natAdd w₁, ← LevelWord.append_castAdd_natAdd w₂,
      mul_smul, mul_smul, smul_levelWord_append, hg₁u']
    change g₂ • (s • LevelWord.append v (g₁.restrict u₁ • t₁)) = LevelWord.append u₂ t₂
    rw [smul_levelWord_append, hsv, hst', smul_levelWord_append, hg₂v', smul_inv_smul]

/-- Inductive $(n \to n + 1)$ level-transitivity criterion. -/
theorem actsTransitivelyOnLevel_succ_iff {G : Subgroup (SeqTreeAut X)} {n : ℕ}
    (hn : ActsTransitivelyOnLevel G n) (v : LevelWord X n) :
    ActsTransitivelyOnLevel G (n + 1) ↔
      ActsTransitivelyOnLevel (vertexStabilizerSectionSubgroup G v) 1 :=
  actsTransitivelyOnLevel_add_iff hn v

theorem actsTransitivelyOnLevel_succ_iff_firstLevelHom {G : Subgroup (SeqTreeAut X)} {n : ℕ}
    (hn : ActsTransitivelyOnLevel G n) (v : LevelWord X n) :
    ActsTransitivelyOnLevel G (n + 1) ↔
      MulAction.IsPretransitive ((vertexStabilizerSectionSubgroup G v).map firstLevelHom)
        (SeqTreeShift X n 0) :=
  (actsTransitivelyOnLevel_succ_iff hn v).trans
    (actsTransitivelyOnLevel_one_iff_map_firstLevelHom _)

theorem actsTransitivelyOnLevel_add_of_section {G : Subgroup (SeqTreeAut X)} {k m : ℕ}
    (hk : ActsTransitivelyOnLevel G k) (v : LevelWord X k)
    {H : Subgroup (SeqTreeAut (SeqTreeShift X k))}
    (hH_le : H ≤ vertexStabilizerSectionSubgroup G v) (hH : ActsTransitivelyOnLevel H m) :
    ActsTransitivelyOnLevel G (k + m) :=
  (actsTransitivelyOnLevel_add_iff hk v).mpr (hH.mono hH_le)

theorem actsTransitivelyOnLevel_succ_of_section {G : Subgroup (SeqTreeAut X)} {n : ℕ}
    (hn : ActsTransitivelyOnLevel G n) (v : LevelWord X n)
    {H : Subgroup (SeqTreeAut (SeqTreeShift X n))}
    (hH_le : H ≤ vertexStabilizerSectionSubgroup G v) (hH : ActsTransitivelyOnLevel H 1) :
    ActsTransitivelyOnLevel G (n + 1) :=
  actsTransitivelyOnLevel_add_of_section hn v hH_le hH

private lemma levelWord_relabel_smul (e : ∀ n, X n ≃ Y n) (n : ℕ) (g : SeqTreeAut X)
    (u : LevelWord X n) :
    relabelMulEquiv e g • levelWordRelabelEquiv e n u =
      levelWordRelabelEquiv e n (g • u) := by
  have hword : (⟨n, relabelMulEquiv e g • levelWordRelabelEquiv e n u⟩ : SeqTreeWord Y) =
      ⟨n, levelWordRelabelEquiv e n (g • u)⟩ := by
    rw [mk_smul_levelWord, relabelMulEquiv_apply]
    have hsymm : (SeqTreeWord.relabelEquiv e).symm ⟨n, levelWordRelabelEquiv e n u⟩ =
        ⟨n, u⟩ := SeqTreeWord.ext rfl fun i hi ↦ (e i).symm_apply_apply (u ⟨i, hi⟩)
    rw [hsymm, ← mk_smul_levelWord]
    exact SeqTreeWord.ext rfl fun _ _ ↦ rfl
  exact eq_of_heq (Sigma.mk.inj_iff.mp hword).2

theorem actsTransitivelyOnLevel_map_relabelMulEquiv (e : ∀ n, X n ≃ Y n)
    (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    ActsTransitivelyOnLevel (G.map (relabelMulEquiv e).toMonoidHom) n ↔
      ActsTransitivelyOnLevel G n := by
  refine ⟨fun h ↦ ⟨fun u v ↦ ?_⟩, fun h ↦ ⟨fun u v ↦ ?_⟩⟩
  · obtain ⟨⟨_, g, hg, rfl⟩, hgu⟩ :=
      h.exists_smul_eq (levelWordRelabelEquiv e n u) (levelWordRelabelEquiv e n v)
    change relabelMulEquiv e g • levelWordRelabelEquiv e n u =
      levelWordRelabelEquiv e n v at hgu
    rw [levelWord_relabel_smul] at hgu
    exact ⟨⟨g, hg⟩, (levelWordRelabelEquiv e n).injective hgu⟩
  · obtain ⟨u', rfl⟩ := (levelWordRelabelEquiv e n).surjective u
    obtain ⟨v', rfl⟩ := (levelWordRelabelEquiv e n).surjective v
    obtain ⟨⟨g, hg⟩, hgu⟩ := h.exists_smul_eq u' v'
    have hgu' : g • u' = v' := hgu
    exact ⟨⟨relabelMulEquiv e g, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩⟩,
      (levelWord_relabel_smul e n g u').trans (congrArg (levelWordRelabelEquiv e n) hgu')⟩

theorem isLevelTransitive_map_relabelMulEquiv (e : ∀ n, X n ≃ Y n)
    (G : Subgroup (SeqTreeAut X)) :
    IsLevelTransitive (G.map (relabelMulEquiv e).toMonoidHom) ↔ IsLevelTransitive G :=
  forall_congr' fun n ↦ actsTransitivelyOnLevel_map_relabelMulEquiv e G n

/-- If $G$ acts transitively on level $1$ and `vertexStabilizerSectionSubgroup G v` contains a
level-transitive subgroup $H_1$, then $G$ is level-transitive. -/
theorem isLevelTransitive_of_section {G : Subgroup (SeqTreeAut X)}
    (h1 : ActsTransitivelyOnLevel G 1) (v : LevelWord X 1)
    {H₁ : Subgroup (SeqTreeAut (SeqTreeShift X 1))}
    (hH₁_le : H₁ ≤ vertexStabilizerSectionSubgroup G v) (hH₁ : IsLevelTransitive H₁) :
    IsLevelTransitive G := by
  intro n; rcases n with _ | m
  · exact actsTransitivelyOnLevel_zero G
  · rw [Nat.add_comm]; exact actsTransitivelyOnLevel_add_of_section h1 v hH₁_le (hH₁ m)

theorem isLevelTransitive_of_rigidSectionSubgroup {G : Subgroup (SeqTreeAut X)}
    (h1 : ActsTransitivelyOnLevel G 1) (x₀ : X 0)
    (hsec : IsLevelTransitive (rigidSectionSubgroup G (LevelWord.singletonEquiv x₀))) :
    IsLevelTransitive G :=
  isLevelTransitive_of_section h1 (LevelWord.singletonEquiv x₀)
    (rigidSectionSubgroup_le_vertexStabilizerSectionSubgroup G (LevelWord.singletonEquiv x₀)) hsec

/-- Every level-transitive subgroup over nontrivial alphabets $X_n$ is infinite. -/
theorem IsLevelTransitive.infinite [hX : ∀ n, Nontrivial (X n)] {G : Subgroup (SeqTreeAut X)}
    (hG : IsLevelTransitive G) : Infinite G := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  set m := Nat.card G
  have hpair : ∀ k, ∃ a b : X k, a ≠ b := fun k ↦ exists_pair_ne (X k)
  choose a b hab using hpair
  let ι : LevelWord (fun _ ↦ Fin 2) m → LevelWord X m :=
    fun w k ↦ if w k = 0 then a k.val else b k.val
  have hinj : Function.Injective ι := fun w₁ w₂ h ↦ funext fun k ↦ by
    have hk := congrFun h k; dsimp [ι] at hk
    have h12 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun t ↦ by omega
    rcases h12 (w₁ k) with h1 | h1 <;> rcases h12 (w₂ k) with h2 | h2
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceIte] at hk; exact absurd hk (hab k.val)
    · simp only [h1, h2, ↓reduceIte] at hk; exact absurd hk.symm (hab k.val)
    · exact h1.trans h2.symm
  let u₀ : LevelWord X m := fun k ↦ a k.val
  have hsurj : Function.Surjective (fun g : G ↦ g • u₀) := fun v ↦ (hG m).exists_smul_eq u₀ v
  have hfin_level : Finite (LevelWord X m) := Finite.of_surjective _ hsurj
  have hle₁ := Nat.card_le_card_of_injective ι hinj
  have hle₂ := Nat.card_le_card_of_surjective _ hsurj
  have hcard_bin : Nat.card (LevelWord (fun _ ↦ Fin 2) m) = 2 ^ m := by
    change Nat.card (Fin m → Fin 2) = 2 ^ m; simp
  rw [hcard_bin] at hle₁
  exact Nat.not_lt.mpr (hle₁.trans hle₂) Nat.lt_two_pow_self

theorem IsLevelTransitive.infinite_of_two_le_card (hX : ∀ n, 2 ≤ Nat.card (X n))
    {G : Subgroup (SeqTreeAut X)} (hG : IsLevelTransitive G) : Infinite G := by
  have hnt : ∀ n, Nontrivial (X n) := fun n ↦ by
    have hfin : Finite (X n) := Nat.finite_of_card_ne_zero (by have := hX n; omega)
    exact Finite.one_lt_card_iff_nontrivial.mp (hX n)
  exact hG.infinite

/-- A subgroup $G \le \mathrm{Aut}(\mathcal{T}_X)$ is a *branch subgroup* if $G$ is
level-transitive and `(rigidLevelStabilizer G n).relIndex G ≠ 0` for every $n \in \mathbb{N}$. -/
@[expose] def IsBranchSubgroup (G : Subgroup (SeqTreeAut X)) : Prop :=
  IsLevelTransitive G ∧ ∀ n : ℕ, (rigidLevelStabilizer G n).relIndex G ≠ 0

/-- Definitional unfolding of `SeqTreeAut.IsBranchSubgroup G`. -/
theorem isBranchSubgroup_def (G : Subgroup (SeqTreeAut X)) :
    IsBranchSubgroup G =
      (IsLevelTransitive G ∧ ∀ n : ℕ, (rigidLevelStabilizer G n).relIndex G ≠ 0) := rfl

@[grind =]
theorem isBranchSubgroup_iff {G : Subgroup (SeqTreeAut X)} :
    IsBranchSubgroup G ↔
      IsLevelTransitive G ∧ ∀ n : ℕ, (rigidLevelStabilizer G n).relIndex G ≠ 0 := Iff.rfl

theorem IsBranchSubgroup.isLevelTransitive {G : Subgroup (SeqTreeAut X)}
    (hG : IsBranchSubgroup G) : IsLevelTransitive G := hG.1

theorem IsBranchSubgroup.relIndex_rigidLevelStabilizer_ne_zero {G : Subgroup (SeqTreeAut X)}
    (hG : IsBranchSubgroup G) (n : ℕ) : (rigidLevelStabilizer G n).relIndex G ≠ 0 := hG.2 n

theorem IsBranchSubgroup.finiteIndex_rigidLevelStabilizer_subgroupOf {G : Subgroup (SeqTreeAut X)}
    (hG : IsBranchSubgroup G) (n : ℕ) : ((rigidLevelStabilizer G n).subgroupOf G).FiniteIndex :=
  ⟨hG.relIndex_rigidLevelStabilizer_ne_zero n⟩

/-- When every level alphabet $X_n$ is nontrivial, every branch subgroup is infinite. -/
theorem IsBranchSubgroup.infinite [∀ n, Nontrivial (X n)] {G : Subgroup (SeqTreeAut X)}
    (hG : IsBranchSubgroup G) : Infinite G := hG.isLevelTransitive.infinite

theorem IsBranchSubgroup.infinite_of_two_le_card (hX : ∀ n, 2 ≤ Nat.card (X n))
    {G : Subgroup (SeqTreeAut X)} (hG : IsBranchSubgroup G) : Infinite G :=
  hG.isLevelTransitive.infinite_of_two_le_card hX

/-- Over levelwise finite alphabets, if $G$ is level-transitive and
$\mathrm{St}_G(n) \le \mathrm{RiSt}_G(n)$ for all $n$, then $G$ is a branch subgroup. -/
theorem IsBranchSubgroup.of_isLevelTransitive_of_levelStabilizer_le [∀ n, Finite (X n)]
    {G : Subgroup (SeqTreeAut X)} (hG : IsLevelTransitive G)
    (hle : ∀ n : ℕ, levelStabilizer G n ≤ rigidLevelStabilizer G n) : IsBranchSubgroup G := by
  refine ⟨hG, fun n ↦ ?_⟩
  have hfin_lvl : ((levelStabilizer G n).subgroupOf G).FiniteIndex := inferInstance
  have hfin : ((rigidLevelStabilizer G n).subgroupOf G).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Subgroup.subgroupOf_mono G (hle n))
  exact @Subgroup.index_ne_zero _ _ _ hfin

private lemma rigidVertexStabilizer_map_relabelMulEquiv (e : ∀ n, X n ≃ Y n)
    (G : Subgroup (SeqTreeAut X)) {n : ℕ} (v : LevelWord X n) :
    (rigidVertexStabilizer G v).map (relabelMulEquiv e).toMonoidHom =
      rigidVertexStabilizer (G.map (relabelMulEquiv e).toMonoidHom)
        (levelWordRelabelEquiv e n v) := by
  ext γ
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, mem_rigidVertexStabilizer_iff]
  have hv_rel : (⟨n, levelWordRelabelEquiv e n v⟩ : SeqTreeWord Y) =
      SeqTreeWord.relabelEquiv e ⟨n, v⟩ := rfl
  refine ⟨?_, ?_⟩
  · rintro ⟨g, ⟨hgG, hgrig⟩, rfl⟩
    refine ⟨⟨g, hgG, rfl⟩, fun u hu ↦ ?_⟩
    have hnot : ¬ (⟨n, v⟩ : SeqTreeWord X) ≤_pref (SeqTreeWord.relabelEquiv e).symm u := by
      intro hp; apply hu; rw [hv_rel]
      have hp' := (SeqTreeWord.relabelEquiv_isPrefix_iff e).mpr hp
      rwa [Equiv.apply_symm_apply] at hp'
    rw [relabelMulEquiv_apply, hgrig _ hnot, Equiv.apply_symm_apply]
  · rintro ⟨⟨g, hgG, rfl⟩, hrig⟩
    refine ⟨g, ⟨hgG, fun u hu ↦ ?_⟩, rfl⟩
    have hnot : ¬ (⟨n, levelWordRelabelEquiv e n v⟩ : SeqTreeWord Y) ≤_pref
        SeqTreeWord.relabelEquiv e u := by
      intro hp; apply hu; rw [hv_rel] at hp; exact (SeqTreeWord.relabelEquiv_isPrefix_iff e).mp hp
    have hgu := hrig (SeqTreeWord.relabelEquiv e u) hnot
    rw [relabelMulEquiv_apply, Equiv.symm_apply_apply] at hgu
    exact (SeqTreeWord.relabelEquiv e).injective hgu

private lemma rigidLevelStabilizer_map_relabelMulEquiv (e : ∀ n, X n ≃ Y n)
    (G : Subgroup (SeqTreeAut X)) (n : ℕ) :
    (rigidLevelStabilizer G n).map (relabelMulEquiv e).toMonoidHom =
      rigidLevelStabilizer (G.map (relabelMulEquiv e).toMonoidHom) n := by
  rw [rigidLevelStabilizer_def, Subgroup.map_iSup, rigidLevelStabilizer_def]
  refine le_antisymm (iSup_le fun v ↦ ?_) (iSup_le fun w ↦ ?_)
  · rw [rigidVertexStabilizer_map_relabelMulEquiv e G v]
    exact le_iSup (fun u ↦ rigidVertexStabilizer (G.map (relabelMulEquiv e).toMonoidHom) u)
      (levelWordRelabelEquiv e n v)
  · obtain ⟨v, rfl⟩ := (levelWordRelabelEquiv e n).surjective w
    rw [← rigidVertexStabilizer_map_relabelMulEquiv e G v]
    exact le_iSup (fun u ↦ (rigidVertexStabilizer G u).map (relabelMulEquiv e).toMonoidHom) v

/-- Branch subgroups are preserved under alphabet relabeling `relabelMulEquiv e`. -/
theorem IsBranchSubgroup.relabelMulEquiv (e : ∀ n, X n ≃ Y n) {G : Subgroup (SeqTreeAut X)}
    (hG : IsBranchSubgroup G) :
    IsBranchSubgroup (G.map (relabelMulEquiv e).toMonoidHom) := by
  refine ⟨(isLevelTransitive_map_relabelMulEquiv e G).mpr hG.isLevelTransitive, fun n ↦ ?_⟩
  rw [← rigidLevelStabilizer_map_relabelMulEquiv e G n]
  let φ : SeqTreeAut X ≃* SeqTreeAut Y := SeqTreeAut.relabelMulEquiv e
  let eG : G ≃* G.map φ.toMonoidHom := φ.subgroupMap G
  let H₁ : Subgroup G := (rigidLevelStabilizer G n).subgroupOf G
  let H₂ : Subgroup (G.map φ.toMonoidHom) :=
    ((rigidLevelStabilizer G n).map φ.toMonoidHom).subgroupOf (G.map φ.toMonoidHom)
  have hfin₁ : H₁.FiniteIndex := hG.finiteIndex_rigidLevelStabilizer_subgroupOf n
  have hfin_q₁ : Finite (G ⧸ H₁) := Subgroup.finite_quotient_of_finiteIndex
  let q : G ⧸ H₁ → G.map φ.toMonoidHom ⧸ H₂ := fun x ↦
    Quotient.liftOn' x (fun g ↦ (eG g : G.map φ.toMonoidHom ⧸ H₂)) fun g₁ g₂ hrel ↦ by
      rw [QuotientGroup.leftRel_apply] at hrel
      refine QuotientGroup.eq.mpr ?_
      change (eG g₁)⁻¹ * (eG g₂) ∈ H₂
      rw [← map_inv, ← map_mul]
      exact Subgroup.mem_map.mpr ⟨(g₁⁻¹ * g₂).val, hrel, rfl⟩
  have hq_surj : Function.Surjective q := fun y ↦ by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    obtain ⟨g₀, hg₀⟩ := eG.surjective g
    exact ⟨(g₀ : G ⧸ H₁), congrArg QuotientGroup.mk hg₀⟩
  have hfin_q₂ : Finite (G.map φ.toMonoidHom ⧸ H₂) := Finite.of_surjective q hq_surj
  have hfin₂ : H₂.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact @Subgroup.index_ne_zero _ _ H₂ hfin₂

/-- When every level alphabet $X_n$ is nontrivial, no commutative subgroup of
`SeqTreeAut X` is a branch subgroup. -/
theorem IsBranchSubgroup.not_isMulCommutative [∀ n, Nontrivial (X n)]
    {G : Subgroup (SeqTreeAut X)} (hG : IsBranchSubgroup G) : ¬ IsMulCommutative G := by
  classical
  intro hcomm
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (X 0)
  let v : LevelWord X 1 := LevelWord.singletonEquiv x
  let w : LevelWord X 1 := LevelWord.singletonEquiv y
  have hvw : v ≠ w := fun h ↦ hxy (LevelWord.singletonEquiv.injective h)
  have htriv : ∀ u : LevelWord X 1, rigidVertexStabilizer G u = ⊥ := fun u ↦ by
    obtain ⟨u', hu'⟩ : ∃ u' : LevelWord X 1, u' ≠ u :=
      if huv : u = v then ⟨w, huv ▸ hvw.symm⟩ else ⟨v, Ne.symm huv⟩
    rw [eq_bot_iff]; intro r hr; rw [Subgroup.mem_bot]
    obtain ⟨⟨g, hgG⟩, hgu⟩ := (hG.isLevelTransitive 1).exists_smul_eq u u'
    have hgu' : g • u = u' := hgu
    have hrG : r ∈ G := rigidVertexStabilizer_le G u hr
    have hcomm_gr : g * r = r * g :=
      congrArg Subtype.val (hcomm.is_comm.comm (⟨g, hgG⟩ : G) ⟨r, hrG⟩)
    have hr_u' : r ∈ rigidVertexStabilizer G u' := by
      rw [← hgu', rigidVertexStabilizer_apply_eq_map_conj hgG u]
      exact Subgroup.mem_map.mpr
        ⟨r, hr, by simpa [MulAut.conj_apply] using (by rw [hcomm_gr, mul_inv_cancel_right] :
          g * r * g⁻¹ = r)⟩
    ext1 z; rw [one_apply]
    by_cases hp : (⟨1, u⟩ : SeqTreeWord X) ≤_pref z
    · exact hr_u'.2 z fun hpu' ↦
        seqTreeWord_not_both_isPrefix_of_incomparable
          (fun h ↦ hu' (seqTreeWord_isPrefix_levelWord_iff.mp h).symm)
          (fun h ↦ hu' (seqTreeWord_isPrefix_levelWord_iff.mp h)) hp hpu'
    · exact hr.2 z hp
  have hrist1 : rigidLevelStabilizer G 1 = ⊥ := by
    rw [rigidLevelStabilizer_def]; exact iSup_eq_bot.mpr htriv
  have hidx := hG.relIndex_rigidLevelStabilizer_ne_zero 1
  rw [hrist1] at hidx
  have hbot : ((⊥ : Subgroup (SeqTreeAut X)).subgroupOf G) = ⊥ := by ext ⟨g, hg⟩; simp
  change ((⊥ : Subgroup (SeqTreeAut X)).subgroupOf G).index ≠ 0 at hidx
  rw [hbot, Subgroup.index_bot] at hidx
  have hfinG : Finite G := Nat.finite_of_card_ne_zero hidx
  exact hG.infinite.false

end BranchGroups

end SeqTreeAut

section Witnesses

namespace SeqTreeAut

variable {X : ℕ → Type*}

private lemma list_prod_rigidLift_fix_of_forall_ne {n : ℕ} (g : SeqTreeAut X)
    (l : List (LevelWord X n)) (hl : l.Nodup) {v₀ : LevelWord X n}
    (hnot : ∀ u ∈ l, u ≠ v₀) (w : SeqTreeWord (SeqTreeShift X n)) :
    (l.map (fun v ↦ rigidLift v (g.restrict v))).prod (SeqTreeWord.append v₀ w) =
      SeqTreeWord.append v₀ w := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons, mul_apply,
      ih hl.2 (fun x hx ↦ hnot x (List.mem_cons_of_mem u hx))]
    have hnot_pref : ¬ (⟨n, u⟩ : SeqTreeWord X) ≤_pref SeqTreeWord.append v₀ w := fun hp ↦
      hnot u List.mem_cons_self <| (funext fun i ↦ hp.2 i).trans (SeqTreeWord.takeLevel_append v₀ w)
    exact rigidLift_of_not_isPrefix hnot_pref (g.restrict u)

private lemma list_prod_rigidLift_apply_append_of_mem {n : ℕ} (g : SeqTreeAut X)
    (l : List (LevelWord X n)) (hl : l.Nodup) {v₀ : LevelWord X n} (hv₀ : v₀ ∈ l)
    (w : SeqTreeWord (SeqTreeShift X n)) :
    (l.map (fun v ↦ rigidLift v (g.restrict v))).prod (SeqTreeWord.append v₀ w) =
      SeqTreeWord.append v₀ (g.restrict v₀ w) := by
  induction l with
  | nil => simp at hv₀
  | cons v l ih =>
    rw [List.nodup_cons] at hl; rw [List.map_cons, List.prod_cons, mul_apply]
    by_cases hv : v = v₀
    · subst hv
      rw [list_prod_rigidLift_fix_of_forall_ne g l hl.2
        (fun u hu (h : u = v) ↦ hl.1 (h ▸ hu)) w, rigidLift_append_word]
    · rw [ih hl.2 ((List.mem_cons.mp hv₀).resolve_left (Ne.symm hv))]
      have hnot_pref :
          ¬ (⟨n, v⟩ : SeqTreeWord X) ≤_pref SeqTreeWord.append v₀ (g.restrict v₀ w) := fun hp ↦
        hv <| (funext fun i ↦ hp.2 i).trans (SeqTreeWord.takeLevel_append v₀ (g.restrict v₀ w))
      exact rigidLift_of_not_isPrefix hnot_pref (g.restrict v)

private lemma list_prod_mem_rigidLevelStabilizer {n : ℕ} (g : SeqTreeAut X)
    (l : List (LevelWord X n)) :
    (l.map (fun v ↦ rigidLift v (g.restrict v))).prod ∈
      rigidLevelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n := by
  induction l with
  | nil => simp
  | cons v l ih =>
    exact Subgroup.mul_mem _ (rigidLift_mem_rigidLevelStabilizer (Subgroup.mem_top _)) ih

/-- Over levelwise finite alphabets, $\mathrm{St}_{\mathrm{Aut}(\mathcal{T}_X)}(n) =
\mathrm{RiSt}_{\mathrm{Aut}(\mathcal{T}_X)}(n)$. -/
theorem levelStabilizer_top_eq_rigidLevelStabilizer [∀ k, Finite (X k)] (n : ℕ) :
    levelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n =
      rigidLevelStabilizer (⊤ : Subgroup (SeqTreeAut X)) n := by
  refine le_antisymm ?_ (rigidLevelStabilizer_le_levelStabilizer ⊤ n)
  classical
  cases nonempty_fintype (LevelWord X n)
  intro g hg
  let l : List (LevelWord X n) := (Finset.univ : Finset (LevelWord X n)).toList
  let p : SeqTreeAut X := (l.map (fun v ↦ rigidLift v (g.restrict v))).prod
  have hp_mem := list_prod_mem_rigidLevelStabilizer g l
  have hp_eq : p = g := by
    ext1 u; by_cases hu : u.1 ≤ n
    · exact ((mem_levelStabilizer_iff_forall_fst_le.mp
        (rigidLevelStabilizer_le_levelStabilizer ⊤ n hp_mem)).2 u hu).trans
        ((mem_levelStabilizer_iff_forall_fst_le.mp hg).2 u hu).symm
    · have hnu : n ≤ u.1 := Nat.le_of_not_ge hu
      let v₀ : LevelWord X n := u.takeLevel hnu
      have hprod := list_prod_rigidLift_apply_append_of_mem g l (Finset.nodup_toList Finset.univ)
        (Finset.mem_toList.mpr (Finset.mem_univ v₀)) (u.drop n)
      conv_lhs => rw [← SeqTreeWord.append_takeLevel_drop u hnu]
      conv_rhs => rw [← SeqTreeWord.append_takeLevel_drop u hnu]
      change p (SeqTreeWord.append v₀ (u.drop n)) = g (SeqTreeWord.append v₀ (u.drop n))
      rw [hprod, apply_append, (levelStabilizer_le_vertexStabilizer ⊤ v₀ hg).2]
  exact hp_eq ▸ hp_mem

/-- Over levelwise finite alphabets, $\mathrm{Aut}(\mathcal{T}_X)$ is a branch subgroup. -/
theorem isBranchSubgroup_top [∀ n, Finite (X n)] :
    IsBranchSubgroup (⊤ : Subgroup (SeqTreeAut X)) :=
  IsBranchSubgroup.of_isLevelTransitive_of_levelStabilizer_le isLevelTransitive_top
    fun n ↦ (levelStabilizer_top_eq_rigidLevelStabilizer n).le

/-- When $X_0$ is nontrivial, `⊥` is not a branch subgroup. -/
theorem not_isBranchSubgroup_bot [Nontrivial (X 0)] :
    ¬ IsBranchSubgroup (⊥ : Subgroup (SeqTreeAut X)) :=
  fun h ↦ not_isLevelTransitive_bot h.isLevelTransitive

end SeqTreeAut

end Witnesses

end
