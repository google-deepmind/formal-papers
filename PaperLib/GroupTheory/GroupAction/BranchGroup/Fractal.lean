module

public import PaperLib.GroupTheory.TreeInvariant.FiniteType

/-!
# Level Rigid Stabilizers, Branch Groups, and Fractal Groups

This module develops conjugation and monotonicity laws for rigid stabilizers, level-$n$ rigid
stabilizers and their finite-alphabet direct-product decomposition, branch, weakly branch, and
weakly regular branch groups, and fractal groups with Albizuri's first-level criterion, building on
`PaperLib.GroupTheory.TreeInvariant.FiniteType`:

1. **Conjugation and monotonicity of rigid stabilizers and rigid section subgroups**:
   The conjugation formula `conj_rigidLift` for canonical rigid lifts, conjugation equivariance of
   `rigidVertexStabilizer` and `rigidSectionSubgroup`, functoriality `rigidSectionSubgroup_append`,
   prefix-antitonicity `rigidVertexStabilizer_append_le`, and triviality of sections on
   prefix-incomparable subtrees (`restrict_eq_one_of_mem_rigidVertexStabilizer_of_incomparable`).
2. **Level-$n$ rigid stabilizers (`TreeAut.levelRigidStabilizer`)**:
   $\mathrm{Rist}_G(n) = \bigsqcup_{v \in X^n} \mathrm{Rist}_G(v)$, containment inside
   $\mathrm{St}_G(n)$, descending filtration, normality inside $G$, and over finite alphabets $X$
   the canonical direct-product isomorphism
   `levelRigidStabilizerMulEquiv : levelRigidStabilizer G n ≃* ∀ v : List.Vector X n,
   rigidSectionSubgroup G v.toList` and geometric-product identification
   `levelRigidStabilizer_eq_geometricProduct`.
3. **Branch, weakly branch, and weakly regular branch groups**:
   `IsBranch`, `IsWeaklyBranch`, `IsWeaklyRegularBranchOver`, `IsWeaklyRegularBranch`,
   non-triviality and infiniteness of rigid stabilizers in weakly branch groups, the implications
   `IsRegularBranchOver.isBranch`, `IsBranch.isWeaklyBranch`,
   `IsRegularBranchOver.isWeaklyRegularBranchOver`, and `IsWeaklyRegularBranchOver.isWeaklyBranch`,
   and the self-similar finite-alphabet characterization `isRegularBranchOver_iff_of_isSelfSimilar`.
4. **Fractal groups (`TreeAut.IsFractal`) and Albizuri's criterion**:
   Single-letter characterization `isFractal_iff_forall_singleton`, Albizuri's first-level
   fractality and level-transitivity proposition
   `isFractal_and_isLevelTransitive_of_actsTransitivelyOnLevel_one`, and positive/negative
   benchmark witnesses (`isFractal_top`, `isBranch_top`, `Fin2.isFractal_zpowers_odometer`,
   `Fin2.not_isWeaklyBranch_zpowers_odometer`).

## Main declarations

- `TreeAut.conj_rigidLift`, `TreeAut.rigidVertexStabilizer_top_apply`,
  `TreeAut.rigidVertexStabilizer_apply_eq_map_conj`,
  `TreeAut.rigidSectionSubgroup_apply_eq_map_conj`,
  `TreeAut.IsSelfSimilar.rigidSectionSubgroup_apply_eq_of_normal`,
  `TreeAut.rigidSectionSubgroup_append`, `TreeAut.rigidVertexStabilizer_append_le`,
  `TreeAut.restrict_eq_one_of_mem_rigidVertexStabilizer_of_incomparable`
- `TreeAut.levelRigidStabilizer`, `TreeAut.instNormalLevelRigidStabilizerSubgroupOf`,
  `TreeAut.mem_levelRigidStabilizer_iff`, `TreeAut.levelRigidStabilizerMulEquiv`,
  `TreeAut.levelRigidStabilizer_eq_geometricProduct`,
  `TreeAut.IsSelfSimilar.levelRigidStabilizer_eq_geometricProduct_of_normal`
- `TreeAut.IsBranch`, `TreeAut.isBranch_iff_relIndex_levelStabilizer`, `TreeAut.IsWeaklyBranch`,
  `TreeAut.IsWeaklyBranch.rigidVertexStabilizer_ne_bot`,
  `TreeAut.IsWeaklyBranch.infinite_levelRigidStabilizer`, `TreeAut.IsBranch.isWeaklyBranch`,
  `TreeAut.IsWeaklyRegularBranchOver`, `TreeAut.IsWeaklyRegularBranch`,
  `TreeAut.IsRegularBranchOver.isWeaklyRegularBranchOver`,
  `TreeAut.IsWeaklyRegularBranchOver.isWeaklyBranch`, `TreeAut.IsRegularBranchOver.isBranch`,
  `TreeAut.isRegularBranchOver_iff_of_isSelfSimilar`
- `TreeAut.IsFractal`, `TreeAut.isFractal_iff_forall_singleton`,
  `TreeAut.isFractal_and_isLevelTransitive_of_actsTransitivelyOnLevel_one`,
  `TreeAut.isFractal_top`, `TreeAut.isBranch_top`, `TreeAut.Fin2.isFractal_zpowers_odometer`,
  `TreeAut.Fin2.not_isWeaklyBranch_zpowers_odometer`

## References

* Sagar Saha, K. V. Krishna, *A Branch Group in a Class of Non-Contracting Weakly Regular Branch
  Groups*, arXiv:2311.06393 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TreeAut

/-! ### 1. Conjugation and Monotonicity of Rigid Stabilizers and Rigid Section Subgroups -/

section RigidConjugation

variable {X : Type*}

/-- Conjugation formula for canonical rigid lifts:
$g\,\iota_v(k)\,g^{-1} = \iota_{g(v)}(g|_v\,k\,(g|_v)^{-1})$ in $\mathrm{Aut}(X^*)$. -/
theorem conj_rigidLift (g : TreeAut X) (v : List X) (k : TreeAut X) :
    g * rigidLift v k * g⁻¹ = rigidLift (g v) (g.restrict v * k * (g.restrict v)⁻¹) := by
  ext1 u
  by_cases hpref : g v <+: u
  · obtain ⟨w, rfl⟩ := hpref
    have hinv : g⁻¹ (g v ++ w) = v ++ (g.restrict v)⁻¹ w := by
      rw [apply_append, inv_apply_self, restrict_inv, inv_apply_self]
    rw [mul_apply, mul_apply, hinv, rigidLift_apply_append, apply_append, rigidLift_apply_append,
      mul_apply, mul_apply]
  · have hnot : ¬ v <+: g⁻¹ u := fun hp ↦ hpref (by simpa using g.isPrefix_apply hp)
    rw [mul_apply, mul_apply, rigidLift_apply_of_not_prefix hnot, apply_inv_self,
      rigidLift_apply_of_not_prefix hpref]

/-- Conjugation equivariance of full rigid vertex stabilizers:
$\mathrm{Rist}_{\mathrm{Aut}(X^*)}(h(v)) = h\,\mathrm{Rist}_{\mathrm{Aut}(X^*)}(v)\,h^{-1}$. -/
theorem rigidVertexStabilizer_top_apply (h : TreeAut X) (v : List X) :
    rigidVertexStabilizer (⊤ : Subgroup (TreeAut X)) (h v) =
      (rigidVertexStabilizer ⊤ v).map (MulAut.conj h).toMonoidHom := by
  ext g
  rw [Subgroup.mem_map]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · refine ⟨rigidLift v ((h.restrict v)⁻¹ * g.restrict (h v) * h.restrict v),
      rigidLift_mem_rigidVertexStabilizer_top v _, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, conj_rigidLift]
    have hconj : h.restrict v * ((h.restrict v)⁻¹ * g.restrict (h v) * h.restrict v) *
        (h.restrict v)⁻¹ = g.restrict (h v) := by group
    rw [hconj, ← eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top hg]
  · rintro ⟨f, hf, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
      eq_rigidLift_restrict_of_mem_rigidVertexStabilizer_top hf, conj_rigidLift]
    exact rigidLift_mem_rigidVertexStabilizer_top (h v) _

/-- Conjugation equivariance of rigid vertex stabilizers for $h \in G$:
$\mathrm{Rist}_G(h(v)) = h\,\mathrm{Rist}_G(v)\,h^{-1}$. -/
theorem rigidVertexStabilizer_apply_eq_map_conj {G : Subgroup (TreeAut X)} {h : TreeAut X}
    (hh : h ∈ G) (v : List X) :
    rigidVertexStabilizer G (h v) =
      (rigidVertexStabilizer G v).map (MulAut.conj h).toMonoidHom := by
  ext g
  rw [rigidVertexStabilizer_eq_inf_top G (h v), Subgroup.mem_inf, rigidVertexStabilizer_top_apply,
    Subgroup.mem_map, Subgroup.mem_map]
  refine ⟨fun ⟨hgG, f, hf_top, hfg⟩ ↦ ?_, ?_⟩
  · refine ⟨f, ⟨?_, hf_top.2⟩, hfg⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hfg
    have hf_eq : f = h⁻¹ * g * h := by rw [← hfg]; group
    exact hf_eq ▸ G.mul_mem (G.mul_mem (G.inv_mem hh) hgG) hh
  · rintro ⟨f, hf, rfl⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    exact ⟨G.mul_mem (G.mul_mem hh hf.1) (G.inv_mem hh), f, ⟨Subgroup.mem_top f, hf.2⟩, rfl⟩

/-- Conjugation equivariance of rigid section subgroups for $h \in G$:
$S_G(h(v)) = h|_v\,S_G(v)\,(h|_v)^{-1}$. -/
theorem rigidSectionSubgroup_apply_eq_map_conj {G : Subgroup (TreeAut X)} {h : TreeAut X}
    (hh : h ∈ G) (v : List X) :
    rigidSectionSubgroup G (h v) =
      (rigidSectionSubgroup G v).map (MulAut.conj (h.restrict v)).toMonoidHom := by
  ext k
  rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, Subgroup.mem_map]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · refine ⟨(h.restrict v)⁻¹ * k * h.restrict v, ?_, ?_⟩
    · rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap]
      have hconj := conj_rigidLift h v ((h.restrict v)⁻¹ * k * h.restrict v)
      have hsec : h.restrict v * ((h.restrict v)⁻¹ * k * h.restrict v) * (h.restrict v)⁻¹ = k := by
        group
      rw [hsec] at hconj
      have heq : rigidLift v ((h.restrict v)⁻¹ * k * h.restrict v) =
          h⁻¹ * rigidLift (h v) k * h := by rw [← hconj]; group
      exact heq ▸ G.mul_mem (G.mul_mem (G.inv_mem hh) hk) hh
    · rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      group
  · rintro ⟨m, hm, rfl⟩
    rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap] at hm
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← conj_rigidLift h v m]
    exact G.mul_mem (G.mul_mem hh hm) (G.inv_mem hh)

/-- For a self-similar subgroup $G$, every rigid section subgroup $S_G(v)$ is contained in $G$. -/
theorem IsSelfSimilar.rigidSectionSubgroup_le {G : Subgroup (TreeAut X)} (hG : IsSelfSimilar G)
    (v : List X) : rigidSectionSubgroup G v ≤ G := fun _ hk ↦ by
  obtain ⟨g, hg, rfl⟩ := mem_rigidSectionSubgroup_iff.mp hk
  exact hG g hg.1 v

/-- Conjugation equivariance of `(rigidSectionSubgroup G v).subgroupOf G` inside a self-similar
subgroup `G`. -/
theorem IsSelfSimilar.rigidSectionSubgroup_subgroupOf_apply_eq_map_conj {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) {h : TreeAut X} (hh : h ∈ G) (v : List X) :
    (rigidSectionSubgroup G (h v)).subgroupOf G =
      ((rigidSectionSubgroup G v).subgroupOf G).map
        (MulAut.conj (⟨h.restrict v, hG h hh v⟩ : G)).toMonoidHom := by
  ext ⟨k, hkG⟩
  rw [Subgroup.mem_subgroupOf, rigidSectionSubgroup_apply_eq_map_conj hh v, Subgroup.mem_map,
    Subgroup.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, hm, hmk⟩
    refine ⟨⟨m, hG.rigidSectionSubgroup_le v hm⟩, hm, Subtype.ext ?_⟩
    simpa [MulAut.conj_apply] using hmk
  · rintro ⟨⟨m, _⟩, hm, hmk⟩
    exact ⟨m, hm, by simpa [MulAut.conj_apply] using congrArg Subtype.val hmk⟩

/-- If $G$ is self-similar and $S_G(v)$ is normal inside $G$, then $S_G(h(v)) = S_G(v)$ for every
$h \in G$. -/
theorem IsSelfSimilar.rigidSectionSubgroup_apply_eq_of_normal {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) {v : List X}
    (hNorm : ((rigidSectionSubgroup G v).subgroupOf G).Normal) {h : TreeAut X} (hh : h ∈ G) :
    rigidSectionSubgroup G (h v) = rigidSectionSubgroup G v := by
  have hsub := hG.rigidSectionSubgroup_subgroupOf_apply_eq_map_conj hh v
  have hmap : ((rigidSectionSubgroup G v).subgroupOf G).map
      (MulAut.conj (⟨h.restrict v, hG h hh v⟩ : G)).toMonoidHom =
      (rigidSectionSubgroup G v).subgroupOf G := by
    ext x
    rw [Subgroup.mem_map]
    refine ⟨?_, fun hx ↦ ⟨⟨h.restrict v, hG h hh v⟩⁻¹ * x * ⟨h.restrict v, hG h hh v⟩,
      hNorm.conj_mem' x hx _, by simp [MulAut.conj_apply, mul_assoc]⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hNorm.conj_mem y hy _
  rw [hmap] at hsub
  ext k
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have hkG : k ∈ G := hG.rigidSectionSubgroup_le (h v) hk
    exact (SetLike.ext_iff.mp hsub ⟨k, hkG⟩).mp hk
  · have hkG : k ∈ G := hG.rigidSectionSubgroup_le v hk
    exact (SetLike.ext_iff.mp hsub ⟨k, hkG⟩).mpr hk

/-- Rigid vertex stabilizers are monotone in the subgroup `G`. -/
theorem rigidVertexStabilizer_mono {G H : Subgroup (TreeAut X)} (hGH : G ≤ H) (v : List X) :
    rigidVertexStabilizer G v ≤ rigidVertexStabilizer H v :=
  fun _ hg ↦ ⟨hGH hg.1, hg.2⟩

/-- Rigid section subgroups are monotone in the subgroup `G`. -/
theorem rigidSectionSubgroup_mono {G H : Subgroup (TreeAut X)} (hGH : G ≤ H) (v : List X) :
    rigidSectionSubgroup G v ≤ rigidSectionSubgroup H v := by
  rw [rigidSectionSubgroup_eq_comap, rigidSectionSubgroup_eq_comap]
  exact Subgroup.comap_mono hGH

/-- At the root word `[]`, `rigidSectionSubgroup G []` equals `G`. -/
@[simp, grind =]
theorem rigidSectionSubgroup_nil (G : Subgroup (TreeAut X)) : rigidSectionSubgroup G [] = G := by
  rw [rigidSectionSubgroup_eq_comap, rigidLift_nil, Subgroup.comap_id]

/-- Functoriality of rigid section subgroups along word concatenation:
$S_G(v w) = S_{S_G(v)}(w)$. -/
theorem rigidSectionSubgroup_append (G : Subgroup (TreeAut X)) (v w : List X) :
    rigidSectionSubgroup G (v ++ w) = rigidSectionSubgroup (rigidSectionSubgroup G v) w := by
  rw [rigidSectionSubgroup_eq_comap, rigidLift_append, ← Subgroup.comap_comap,
    ← rigidSectionSubgroup_eq_comap, ← rigidSectionSubgroup_eq_comap]

/-- Prefix-antitonicity of rigid vertex stabilizers:
$\mathrm{Rist}_G(v w) \le \mathrm{Rist}_G(v)$. -/
theorem rigidVertexStabilizer_append_le (G : Subgroup (TreeAut X)) (v w : List X) :
    rigidVertexStabilizer G (v ++ w) ≤ rigidVertexStabilizer G v :=
  fun _ hg ↦ ⟨hg.1, fun u hu ↦ hg.2 u fun hp ↦ hu ((List.prefix_append v w).trans hp)⟩

/-- If $u, v \in X^*$ are prefix-incomparable ($u \not\le_{\mathrm{pref}} v$ and
$v \not\le_{\mathrm{pref}} u$), then every $g \in \mathrm{Rist}_G(v)$ has trivial section
$g|_u = 1$. -/
theorem restrict_eq_one_of_mem_rigidVertexStabilizer_of_incomparable {G : Subgroup (TreeAut X)}
    {u v : List X} (huv : ¬ u <+: v) (hvu : ¬ v <+: u) {g : TreeAut X}
    (hg : g ∈ rigidVertexStabilizer G v) : g.restrict u = 1 := by
  refine ((eq_restrict_iff g u).mpr fun w ↦ ?_).symm
  have hgu : g u = u := hg.2 u hvu
  have hnot : ¬ v <+: u ++ w := fun hv ↦ by
    have hu_pref : u <+: u ++ w := List.prefix_append u w
    rw [List.prefix_iff_eq_take] at hv hu_pref
    rcases le_total u.length v.length with hle | hle
    · apply huv
      rw [List.prefix_iff_eq_take, hv, List.take_take, Nat.min_eq_left hle, ← hu_pref]
    · apply hvu
      rw [List.prefix_iff_eq_take, hu_pref, List.take_take, Nat.min_eq_left hle, ← hv]
  rw [hg.2 (u ++ w) hnot, hgu, one_apply]

end RigidConjugation

/-! ### 2. Level-$n$ Rigid Stabilizers and Direct-Product Decomposition -/

section LevelRigidStabilizer

variable {X : Type*}

/-- Level-$n$ rigid stabilizer $\mathrm{Rist}_G(n) := \bigsqcup_{v \in X^n} \mathrm{Rist}_G(v) \le
\mathrm{Aut}(X^*)$. -/
def levelRigidStabilizer (G : Subgroup (TreeAut X)) (n : ℕ) : Subgroup (TreeAut X) :=
  ⨆ v : List.Vector X n, rigidVertexStabilizer G v.toList

/-- Definitional unfolding of `TreeAut.levelRigidStabilizer G n`. -/
theorem levelRigidStabilizer_def (G : Subgroup (TreeAut X)) (n : ℕ) :
    levelRigidStabilizer G n = ⨆ v : List.Vector X n, rigidVertexStabilizer G v.toList := rfl

/-- Every rigid vertex stabilizer at $v \in X^n$ is contained in $\mathrm{Rist}_G(n)$. -/
theorem rigidVertexStabilizer_le_levelRigidStabilizer (G : Subgroup (TreeAut X)) {n : ℕ}
    (v : List.Vector X n) :
    rigidVertexStabilizer G v.toList ≤ levelRigidStabilizer G n :=
  le_iSup (fun u : List.Vector X n ↦ rigidVertexStabilizer G u.toList) v

/-- For any word $v \in X^*$, $\mathrm{Rist}_G(v) \le \mathrm{Rist}_G(|v|)$. -/
theorem rigidVertexStabilizer_le_levelRigidStabilizer_length (G : Subgroup (TreeAut X))
    (v : List X) : rigidVertexStabilizer G v ≤ levelRigidStabilizer G v.length :=
  rigidVertexStabilizer_le_levelRigidStabilizer G ⟨v, rfl⟩

/-- Every rigid vertex stabilizer $\mathrm{Rist}_G(v)$ fixes level $|v|$:
$\mathrm{Rist}_G(v) \le \mathrm{St}_G(|v|)$. -/
theorem rigidVertexStabilizer_le_levelStabilizer (G : Subgroup (TreeAut X)) (v : List X) :
    rigidVertexStabilizer G v ≤ levelStabilizer G v.length := fun g hg ↦ by
  rw [mem_levelStabilizer_iff_forall_length_eq]
  refine ⟨hg.1, fun u hu ↦ ?_⟩
  by_cases hp : v <+: u
  · have heq : v = u := by
      rw [List.prefix_iff_eq_take] at hp
      rw [hp, ← hu, List.take_length]
    exact heq ▸ (rigidVertexStabilizer_le_vertexStabilizer G v hg).2
  · exact hg.2 u hp

/-- The level-$n$ rigid stabilizer is contained in the level-$n$ stabilizer:
$\mathrm{Rist}_G(n) \le \mathrm{St}_G(n)$. -/
theorem levelRigidStabilizer_le_levelStabilizer (G : Subgroup (TreeAut X)) (n : ℕ) :
    levelRigidStabilizer G n ≤ levelStabilizer G n :=
  iSup_le fun v ↦ by
    simpa [v.toList_length] using rigidVertexStabilizer_le_levelStabilizer G v.toList

/-- Every level-$n$ rigid stabilizer $\mathrm{Rist}_G(n)$ is contained in $G$. -/
theorem levelRigidStabilizer_le (G : Subgroup (TreeAut X)) (n : ℕ) :
    levelRigidStabilizer G n ≤ G :=
  (levelRigidStabilizer_le_levelStabilizer G n).trans (levelStabilizer_le G n)

/-- At level `0`, `levelRigidStabilizer G 0` equals `G`. -/
@[simp, grind =]
theorem levelRigidStabilizer_zero (G : Subgroup (TreeAut X)) : levelRigidStabilizer G 0 = G := by
  refine le_antisymm (levelRigidStabilizer_le G 0) ?_
  have hle := rigidVertexStabilizer_le_levelRigidStabilizer G (⟨[], rfl⟩ : List.Vector X 0)
  simpa using hle

/-- Level rigid stabilizers are monotone in the subgroup `G`. -/
theorem levelRigidStabilizer_mono {G H : Subgroup (TreeAut X)} (hGH : G ≤ H) (n : ℕ) :
    levelRigidStabilizer G n ≤ levelRigidStabilizer H n :=
  iSup_mono fun v ↦ rigidVertexStabilizer_mono hGH v.toList

/-- Level rigid stabilizers form a descending filtration:
$m \le n \implies \mathrm{Rist}_G(n) \le \mathrm{Rist}_G(m)$. -/
theorem levelRigidStabilizer_antitone (G : Subgroup (TreeAut X)) {m n : ℕ} (h : m ≤ n) :
    levelRigidStabilizer G n ≤ levelRigidStabilizer G m :=
  iSup_le fun v ↦ by
    let u : List.Vector X m :=
      ⟨v.toList.take m, by rw [List.length_take, v.toList_length, Nat.min_eq_left h]⟩
    have hv_eq : v.toList = u.toList ++ v.toList.drop m := (List.take_append_drop m v.toList).symm
    have hle : rigidVertexStabilizer G v.toList ≤ rigidVertexStabilizer G u.toList := by
      conv_lhs => rw [hv_eq]
      exact rigidVertexStabilizer_append_le G u.toList (v.toList.drop m)
    exact hle.trans (rigidVertexStabilizer_le_levelRigidStabilizer G u)

/-- Conjugation invariance of $\mathrm{Rist}_G(n)$ under any $h \in G$. -/
theorem levelRigidStabilizer_map_conj {G : Subgroup (TreeAut X)} {h : TreeAut X} (hh : h ∈ G)
    (n : ℕ) :
    (levelRigidStabilizer G n).map (MulAut.conj h).toMonoidHom = levelRigidStabilizer G n := by
  have hle : ∀ {k : TreeAut X}, k ∈ G →
      (levelRigidStabilizer G n).map (MulAut.conj k).toMonoidHom ≤ levelRigidStabilizer G n :=
    fun {k} hk ↦ by
      rw [Subgroup.map_le_iff_le_comap]
      refine iSup_le fun v ↦ ?_
      rw [← Subgroup.map_le_iff_le_comap, ← rigidVertexStabilizer_apply_eq_map_conj hk v.toList]
      exact rigidVertexStabilizer_le_levelRigidStabilizer G (k • v)
  refine le_antisymm (hle hh) fun g hg ↦ ?_
  have hg' : h⁻¹ * g * h ∈ levelRigidStabilizer G n :=
    hle (G.inv_mem hh) ⟨g, hg, rfl⟩
  exact ⟨h⁻¹ * g * h, hg', by simp [MulAut.conj_apply, mul_assoc]⟩

/-- For every subgroup $G \le \mathrm{Aut}(X^*)$ and $n \in \mathbb{N}$, $\mathrm{Rist}_G(n)$ is a
normal subgroup inside $G$. -/
instance instNormalLevelRigidStabilizerSubgroupOf (G : Subgroup (TreeAut X)) (n : ℕ) :
    ((levelRigidStabilizer G n).subgroupOf G).Normal where
  conj_mem x hx h := by
    change h.val * x.val * h.val⁻¹ ∈ levelRigidStabilizer G n
    rw [← levelRigidStabilizer_map_conj h.property n]
    exact ⟨x.val, hx, rfl⟩

/-- The full level-$n$ rigid stabilizer $\mathrm{Rist}_{\mathrm{Aut}(X^*)}(n)$ is normal in
$\mathrm{Aut}(X^*)$. -/
instance instNormalLevelRigidStabilizerTop (n : ℕ) :
    (levelRigidStabilizer (⊤ : Subgroup (TreeAut X)) n).Normal where
  conj_mem x hx h := by
    rw [← levelRigidStabilizer_map_conj (Subgroup.mem_top h) n]
    exact ⟨x, hx, rfl⟩

private theorem not_prefix_of_vector_ne {n : ℕ} {u v : List.Vector X n} (huv : u ≠ v) :
    ¬ u.toList <+: v.toList := fun hp ↦ huv <| List.Vector.eq _ _ <| by
  rw [List.prefix_iff_eq_take] at hp
  rw [hp, u.toList_length, List.take_of_length_le v.toList_length.le]

private theorem fix_vector_of_mem_levelStabilizer_top {n : ℕ} {g : TreeAut X}
    (hg : g ∈ levelStabilizer (⊤ : Subgroup (TreeAut X)) n) (v : List.Vector X n) :
    g v.toList = v.toList :=
  (mem_levelStabilizer_iff_forall_length_eq.mp hg).2 v.toList v.toList_length

/-- Every element of `levelRigidStabilizer G n` fixes level `n` and has all depth-`n` sections in
the corresponding `rigidSectionSubgroup`. -/
theorem mem_levelStabilizer_and_restrict_mem_of_mem_levelRigidStabilizer
    {G : Subgroup (TreeAut X)} {n : ℕ} {g : TreeAut X} (hg : g ∈ levelRigidStabilizer G n) :
    g ∈ levelStabilizer ⊤ n ∧
      ∀ v : List.Vector X n, g.restrict v.toList ∈ rigidSectionSubgroup G v.toList := by
  let P : Subgroup (TreeAut X) :=
    { carrier := {f | f ∈ levelStabilizer ⊤ n ∧
        ∀ v : List.Vector X n, f.restrict v.toList ∈ rigidSectionSubgroup G v.toList}
      one_mem' := ⟨Subgroup.one_mem _, fun v ↦ by rw [one_restrict]; exact Subgroup.one_mem _⟩
      mul_mem' := fun {f₁ f₂} hf₁ hf₂ ↦ ⟨Subgroup.mul_mem _ hf₁.1 hf₂.1, fun v ↦ by
        rw [restrict_mul, fix_vector_of_mem_levelStabilizer_top hf₂.1 v]
        exact Subgroup.mul_mem _ (hf₁.2 v) (hf₂.2 v)⟩
      inv_mem' := fun {f} hf ↦ ⟨Subgroup.inv_mem _ hf.1, fun v ↦ by
        rw [restrict_inv, fix_vector_of_mem_levelStabilizer_top (Subgroup.inv_mem _ hf.1) v]
        exact Subgroup.inv_mem _ (hf.2 v)⟩ }
  suffices levelRigidStabilizer G n ≤ P from this hg
  refine iSup_le fun u f hf ↦ ⟨levelStabilizer_mono le_top n
    (u.toList_length ▸ rigidVertexStabilizer_le_levelStabilizer G u.toList hf), fun v ↦ ?_⟩
  classical
  by_cases hvu : v = u
  · subst hvu
    exact mem_rigidSectionSubgroup_iff.mpr ⟨f, hf, rfl⟩
  · rw [restrict_eq_one_of_mem_rigidVertexStabilizer_of_incomparable
      (not_prefix_of_vector_ne hvu) (not_prefix_of_vector_ne (Ne.symm hvu)) hf]
    exact Subgroup.one_mem _

/-- Over a finite alphabet $X$, an automorphism $g \in \mathrm{Aut}(X^*)$ belongs to
$\mathrm{Rist}_G(n)$ if and only if $g \in \mathrm{St}_{\mathrm{Aut}(X^*)}(n)$ and
$g|_v \in S_G(v)$ for every $v \in X^n$. -/
theorem mem_levelRigidStabilizer_iff [Finite X] {G : Subgroup (TreeAut X)} {n : ℕ}
    {g : TreeAut X} :
    g ∈ levelRigidStabilizer G n ↔
      g ∈ levelStabilizer ⊤ n ∧
        ∀ v : List.Vector X n, g.restrict v.toList ∈ rigidSectionSubgroup G v.toList := by
  refine ⟨mem_levelStabilizer_and_restrict_mem_of_mem_levelRigidStabilizer, fun ⟨hg_st, hsec⟩ ↦ ?_⟩
  classical
  cases nonempty_fintype X
  have hprod : ∀ s : Finset (List.Vector X n),
      ∃ h ∈ levelRigidStabilizer G n,
        h ∈ levelStabilizer ⊤ n ∧
          (∀ u ∈ s, h.restrict u.toList = g.restrict u.toList) ∧
          (∀ u, u ∉ s → h.restrict u.toList = 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨1, Subgroup.one_mem _, Subgroup.one_mem _, fun _ hu ↦ by simp at hu,
        fun _ _ ↦ one_restrict _⟩
    | @insert v s hv ih =>
      obtain ⟨h, hh_rist, hh_st, hh_in, hh_out⟩ := ih
      let fv : TreeAut X := rigidLift v.toList (g.restrict v.toList)
      have hfv_G : fv ∈ G := by
        have hv_mem := hsec v
        rwa [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap] at hv_mem
      have hfv_rist : fv ∈ rigidVertexStabilizer G v.toList :=
        ⟨hfv_G, fun z hz ↦ rigidLift_apply_of_not_prefix hz _⟩
      have hfv_st : fv ∈ levelStabilizer ⊤ n :=
        levelStabilizer_mono le_top n
          (v.toList_length ▸ rigidVertexStabilizer_le_levelStabilizer G v.toList hfv_rist)
      refine ⟨fv * h,
        Subgroup.mul_mem _ (rigidVertexStabilizer_le_levelRigidStabilizer G v hfv_rist) hh_rist,
        Subgroup.mul_mem _ hfv_st hh_st, ?_, ?_⟩
      · intro u hu
        rw [restrict_mul, fix_vector_of_mem_levelStabilizer_top hh_st u]
        rcases Finset.mem_insert.mp hu with rfl | hus
        · rw [hh_out u hv, mul_one, restrict_rigidLift_self]
        · have huv : u ≠ v := fun heq ↦ hv (heq ▸ hus)
          rw [restrict_eq_one_of_mem_rigidVertexStabilizer_of_incomparable
            (not_prefix_of_vector_ne huv) (not_prefix_of_vector_ne huv.symm) hfv_rist,
            one_mul, hh_in u hus]
      · intro u hu
        have huv : u ≠ v := fun heq ↦ hu (Finset.mem_insert.mpr (Or.inl heq))
        have hus : u ∉ s := fun hm ↦ hu (Finset.mem_insert.mpr (Or.inr hm))
        rw [restrict_mul, fix_vector_of_mem_levelStabilizer_top hh_st u,
          restrict_eq_one_of_mem_rigidVertexStabilizer_of_incomparable
            (not_prefix_of_vector_ne huv) (not_prefix_of_vector_ne huv.symm) hfv_rist,
          hh_out u hus, one_mul]
  obtain ⟨h, hh_rist, hh_st, hh_univ, _⟩ := hprod Finset.univ
  have hhg : h = g := by
    rw [← geometricProductLift_restrict_eq hh_st, ← geometricProductLift_restrict_eq hg_st]
    exact congrArg (geometricProductLift n) (funext fun u ↦ hh_univ u (Finset.mem_univ u))
  exact hhg ▸ hh_rist

/-- Over a finite alphabet $X$, canonical direct-product isomorphism
$\mathrm{Rist}_G(n) \xrightarrow{\sim} \prod_{v \in X^n} S_G(v)$ sending
$g \mapsto (v \mapsto g|_v)$. -/
def levelRigidStabilizerMulEquiv [Finite X] (G : Subgroup (TreeAut X)) (n : ℕ) :
    levelRigidStabilizer G n ≃* (∀ v : List.Vector X n, rigidSectionSubgroup G v.toList) where
  toFun g v := ⟨g.val.restrict v.toList, (mem_levelRigidStabilizer_iff.mp g.property).2 v⟩
  invFun f := ⟨geometricProductLift n (fun v ↦ (f v).val),
    mem_levelRigidStabilizer_iff.mpr ⟨geometricProductLift_mem_levelStabilizer n _,
      fun v ↦ by rw [restrict_geometricProductLift]; exact (f v).property⟩⟩
  left_inv g := Subtype.ext
    (geometricProductLift_restrict_eq (mem_levelRigidStabilizer_iff.mp g.property).1)
  right_inv f := funext fun v ↦ Subtype.ext (restrict_geometricProductLift n (fun u ↦ (f u).val) v)
  map_mul' g₁ g₂ := funext fun v ↦ Subtype.ext <| by
    change (g₁.val * g₂.val).restrict v.toList = g₁.val.restrict v.toList * g₂.val.restrict v.toList
    rw [restrict_mul,
      fix_vector_of_mem_levelStabilizer_top (mem_levelRigidStabilizer_iff.mp g₂.property).1 v]

/-- Forward evaluation of `levelRigidStabilizerMulEquiv G n` at coordinate `v : List.Vector X n`. -/
@[simp, grind =]
theorem levelRigidStabilizerMulEquiv_apply_coe [Finite X] (G : Subgroup (TreeAut X)) (n : ℕ)
    (g : levelRigidStabilizer G n) (v : List.Vector X n) :
    ((levelRigidStabilizerMulEquiv G n g v : rigidSectionSubgroup G v.toList) : TreeAut X) =
      g.val.restrict v.toList := rfl

/-- Inverse evaluation of `levelRigidStabilizerMulEquiv G n` has section `(f v).1` at `v`. -/
@[simp, grind =]
theorem restrict_levelRigidStabilizerMulEquiv_symm [Finite X] (G : Subgroup (TreeAut X)) (n : ℕ)
    (f : ∀ v : List.Vector X n, rigidSectionSubgroup G v.toList) (v : List.Vector X n) :
    ((levelRigidStabilizerMulEquiv G n).symm f : TreeAut X).restrict v.toList = (f v).val :=
  restrict_geometricProductLift n (fun u ↦ (f u).val) v

/-- Over a finite alphabet $X$, if $S_G(v) = K$ for every $v \in X^n$, then
$\mathrm{Rist}_G(n) = K_n$ (`geometricProduct K n`). -/
theorem levelRigidStabilizer_eq_geometricProduct [Finite X] {G K : Subgroup (TreeAut X)} {n : ℕ}
    (hK : ∀ v : List.Vector X n, rigidSectionSubgroup G v.toList = K) :
    levelRigidStabilizer G n = geometricProduct K n := by
  ext g
  rw [mem_levelRigidStabilizer_iff, mem_geometricProduct_iff]
  simp_rw [hK]

/-- Over a finite alphabet $X$, if $G$ is self-similar and acts transitively on level $n$, and
$S_G(v_0) = K$ at a single vertex $v_0 \in X^n$ for a normal subgroup $K$ of $G$, then
$\mathrm{Rist}_G(n) = K_n$. -/
theorem IsSelfSimilar.levelRigidStabilizer_eq_geometricProduct_of_normal [Finite X]
    {G K : Subgroup (TreeAut X)} {n : ℕ} (hG : IsSelfSimilar G)
    (htr : ActsTransitivelyOnLevel G n) (hNorm : (K.subgroupOf G).Normal)
    (v₀ : List.Vector X n) (hv₀ : rigidSectionSubgroup G v₀.toList = K) :
    levelRigidStabilizer G n = geometricProduct K n := by
  refine levelRigidStabilizer_eq_geometricProduct fun v ↦ ?_
  obtain ⟨⟨h, hh⟩, hhv⟩ := htr.exists_smul_eq v₀ v
  have hlist : h v₀.toList = v.toList := congrArg List.Vector.toList hhv
  have hNorm₀ : ((rigidSectionSubgroup G v₀.toList).subgroupOf G).Normal := hv₀ ▸ hNorm
  rw [← hlist, hG.rigidSectionSubgroup_apply_eq_of_normal hNorm₀ hh, hv₀]

/-- Over a finite alphabet $X$, $\mathrm{Rist}_{\mathrm{Aut}(X^*)}(n) =
\mathrm{St}_{\mathrm{Aut}(X^*)}(n)$. -/
@[simp, grind =]
theorem levelRigidStabilizer_top [Finite X] (n : ℕ) :
    levelRigidStabilizer (⊤ : Subgroup (TreeAut X)) n = levelStabilizer ⊤ n := by
  have hsec : ∀ v : List.Vector X n,
      rigidSectionSubgroup (⊤ : Subgroup (TreeAut X)) v.toList = ⊤ := fun v ↦ by
    rw [rigidSectionSubgroup_eq_comap, Subgroup.comap_top]
  rw [levelRigidStabilizer_eq_geometricProduct hsec, geometricProduct_top]

end LevelRigidStabilizer

/-! ### 3. Branch Groups and Weakly Branch Groups -/

section BranchAndWeaklyBranch

variable {X : Type*}

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is a branch group if $G$ is level-transitive and
$[G : \mathrm{Rist}_G(n)]$ is finite (`relIndex ≠ 0`) for every $n \in \mathbb{N}$. -/
def IsBranch (G : Subgroup (TreeAut X)) : Prop :=
  IsLevelTransitive G ∧ ∀ n : ℕ, (levelRigidStabilizer G n).relIndex G ≠ 0

/-- Definitional unfolding of `TreeAut.IsBranch G`. -/
theorem isBranch_def (G : Subgroup (TreeAut X)) :
    IsBranch G = (IsLevelTransitive G ∧ ∀ n : ℕ, (levelRigidStabilizer G n).relIndex G ≠ 0) := rfl

/-- Characterization of `TreeAut.IsBranch G`. -/
@[simp, grind =]
theorem isBranch_iff {G : Subgroup (TreeAut X)} :
    IsBranch G ↔ IsLevelTransitive G ∧ ∀ n : ℕ, (levelRigidStabilizer G n).relIndex G ≠ 0 :=
  Iff.rfl

/-- Every branch group is level-transitive. -/
theorem IsBranch.isLevelTransitive {G : Subgroup (TreeAut X)} (h : IsBranch G) :
    IsLevelTransitive G := h.1

/-- In a branch group $G$, $\mathrm{Rist}_G(n)$ has finite relative index in $G$ at every level
$n$. -/
theorem IsBranch.relIndex_levelRigidStabilizer_ne_zero {G : Subgroup (TreeAut X)} (h : IsBranch G)
    (n : ℕ) : (levelRigidStabilizer G n).relIndex G ≠ 0 := h.2 n

/-- In a branch group $G$, `(levelRigidStabilizer G n).subgroupOf G` has `FiniteIndex` in `G`. -/
theorem IsBranch.finiteIndex_levelRigidStabilizer_subgroupOf {G : Subgroup (TreeAut X)}
    (h : IsBranch G) (n : ℕ) : ((levelRigidStabilizer G n).subgroupOf G).FiniteIndex :=
  ⟨h.relIndex_levelRigidStabilizer_ne_zero n⟩

/-- Over a finite alphabet $X$, $G$ is a branch group if and only if $G$ is level-transitive and
$[\mathrm{St}_G(n) : \mathrm{Rist}_G(n)]$ is finite for every $n \in \mathbb{N}$. -/
theorem isBranch_iff_relIndex_levelStabilizer [Finite X] {G : Subgroup (TreeAut X)} :
    IsBranch G ↔
      IsLevelTransitive G ∧
        ∀ n : ℕ, (levelRigidStabilizer G n).relIndex (levelStabilizer G n) ≠ 0 := by
  rw [isBranch_iff]
  refine and_congr_right' (forall_congr' fun n ↦ ?_)
  rw [← Subgroup.relIndex_mul_relIndex (levelRigidStabilizer G n) (levelStabilizer G n) G
    (levelRigidStabilizer_le_levelStabilizer G n) (levelStabilizer_le G n)]
  exact ⟨left_ne_zero_of_mul, fun h ↦ mul_ne_zero h (relIndex_levelStabilizer_ne_zero G n)⟩

/-- Over a nontrivial alphabet $X$, every branch group is infinite. -/
theorem IsBranch.infinite [Nontrivial X] {G : Subgroup (TreeAut X)} (h : IsBranch G) :
    Infinite G :=
  h.isLevelTransitive.infinite

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is a weakly branch group if $G$ is level-transitive and
$\mathrm{Rist}_G(n) \neq \bot$ for every $n \in \mathbb{N}$. -/
def IsWeaklyBranch (G : Subgroup (TreeAut X)) : Prop :=
  IsLevelTransitive G ∧ ∀ n : ℕ, levelRigidStabilizer G n ≠ ⊥

/-- Definitional unfolding of `TreeAut.IsWeaklyBranch G`. -/
theorem isWeaklyBranch_def (G : Subgroup (TreeAut X)) :
    IsWeaklyBranch G = (IsLevelTransitive G ∧ ∀ n : ℕ, levelRigidStabilizer G n ≠ ⊥) := rfl

/-- Characterization of `TreeAut.IsWeaklyBranch G`. -/
@[simp, grind =]
theorem isWeaklyBranch_iff {G : Subgroup (TreeAut X)} :
    IsWeaklyBranch G ↔ IsLevelTransitive G ∧ ∀ n : ℕ, levelRigidStabilizer G n ≠ ⊥ := Iff.rfl

/-- Every weakly branch group is level-transitive. -/
theorem IsWeaklyBranch.isLevelTransitive {G : Subgroup (TreeAut X)} (h : IsWeaklyBranch G) :
    IsLevelTransitive G := h.1

/-- In a weakly branch group $G$, $\mathrm{Rist}_G(n) \neq \bot$ for every $n \in \mathbb{N}$. -/
theorem IsWeaklyBranch.levelRigidStabilizer_ne_bot {G : Subgroup (TreeAut X)}
    (h : IsWeaklyBranch G) (n : ℕ) : levelRigidStabilizer G n ≠ ⊥ := h.2 n

/-- In a weakly branch group $G$, every rigid vertex stabilizer $\mathrm{Rist}_G(v)$ is
nontrivial. -/
theorem IsWeaklyBranch.rigidVertexStabilizer_ne_bot {G : Subgroup (TreeAut X)}
    (h : IsWeaklyBranch G) (v : List X) : rigidVertexStabilizer G v ≠ ⊥ := by
  intro hbot
  apply h.levelRigidStabilizer_ne_bot v.length
  rw [levelRigidStabilizer_def, iSup_eq_bot]
  intro u
  obtain ⟨⟨g, hg⟩, hgu⟩ := (h.isLevelTransitive v.length).exists_smul_eq ⟨v, rfl⟩ u
  have hlist : g v = u.toList := congrArg List.Vector.toList hgu
  rw [← hlist, rigidVertexStabilizer_apply_eq_map_conj hg v, hbot, Subgroup.map_bot]

/-- Over a nontrivial alphabet $X$, every rigid vertex stabilizer $\mathrm{Rist}_G(v)$ of a weakly
branch group $G$ is infinite. -/
theorem IsWeaklyBranch.infinite_rigidVertexStabilizer [Nontrivial X] {G : Subgroup (TreeAut X)}
    (h : IsWeaklyBranch G) (v : List X) : Infinite (rigidVertexStabilizer G v) := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let w : ℕ → List X := fun k ↦ v ++ (List.replicate k x ++ [y])
  have hincomp : ∀ {j k : ℕ}, j < k → ¬ w j <+: w k ∧ ¬ w k <+: w j := fun {j k} hjk ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have hk_eq : List.replicate k x ++ [y] =
          List.replicate j x ++ (x :: (List.replicate (k - 1 - j) x ++ [y])) := by
        have hk_rep : List.replicate k x =
            List.replicate j x ++ (x :: List.replicate (k - 1 - j) x) := by
          rw [← List.replicate_succ, ← List.replicate_add, show j + (k - 1 - j + 1) = k by omega]
        rw [hk_rep, List.append_assoc, List.cons_append]
      dsimp [w] at hp
      rw [hk_eq] at hp
      obtain ⟨t, ht⟩ := hp
      simp only [List.append_assoc, List.singleton_append] at ht
      have ht1 := List.append_cancel_left ht
      have ht2 := List.append_cancel_left ht1
      exact hxy (List.cons.injEq _ _ _ _ |>.mp ht2).1.symm
    · have hlen := hp.length_le
      simp only [w, List.length_append, List.length_replicate, List.length_singleton] at hlen
      omega
  have hex : ∀ k : ℕ, ∃ g : TreeAut X, g ∈ rigidVertexStabilizer G (w k) ∧ g ≠ 1 := fun k ↦ by
    by_contra! hall
    apply h.rigidVertexStabilizer_ne_bot (w k)
    rw [eq_bot_iff]
    exact fun g hg ↦ Subgroup.mem_bot.mpr (hall g hg)
  choose g hg_mem hg_ne using hex
  let f : ℕ → rigidVertexStabilizer G v := fun k ↦
    ⟨g k, rigidVertexStabilizer_append_le G v (List.replicate k x ++ [y]) (hg_mem k)⟩
  refine Infinite.of_injective f fun j k hjk ↦ ?_
  by_contra hne
  have hgj_eq : g j = g k := congrArg Subtype.val hjk
  have hin : ¬ w j <+: w k ∧ ¬ w k <+: w j := by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hincomp hlt
    · exact (hincomp hgt).symm
  have hex_z : ∃ z : List X, g j z ≠ z := by
    by_contra! hfix
    exact hg_ne j (ext hfix)
  obtain ⟨z, hz⟩ := hex_z
  have hwj_z : w j <+: z := by
    by_contra hnot
    exact hz ((hg_mem j).2 z hnot)
  have hnot_wk_z : ¬ w k <+: z := fun hwk_z ↦ by
    rw [List.prefix_iff_eq_take] at hwj_z hwk_z
    rcases le_total (w j).length (w k).length with hle | hle
    · apply hin.1
      rw [List.prefix_iff_eq_take, hwk_z, List.take_take, Nat.min_eq_left hle, ← hwj_z]
    · apply hin.2
      rw [List.prefix_iff_eq_take, hwj_z, List.take_take, Nat.min_eq_left hle, ← hwk_z]
  exact hz (hgj_eq ▸ (hg_mem k).2 z hnot_wk_z)

/-- Over a nontrivial alphabet $X$, every level-$n$ rigid stabilizer $\mathrm{Rist}_G(n)$ of a
weakly branch group $G$ is infinite. -/
theorem IsWeaklyBranch.infinite_levelRigidStabilizer [Nontrivial X] {G : Subgroup (TreeAut X)}
    (h : IsWeaklyBranch G) (n : ℕ) : Infinite (levelRigidStabilizer G n) := by
  obtain ⟨x, _, _⟩ := exists_pair_ne X
  let v₀ : List.Vector X n := ⟨List.replicate n x, List.length_replicate⟩
  have : Infinite (rigidVertexStabilizer G v₀.toList) := h.infinite_rigidVertexStabilizer v₀.toList
  exact Infinite.of_injective
    (Subgroup.inclusion (rigidVertexStabilizer_le_levelRigidStabilizer G v₀))
    (Subgroup.inclusion_injective _)

/-- Over a nontrivial alphabet $X$, every branch group is a weakly branch group. -/
theorem IsBranch.isWeaklyBranch [Nontrivial X] {G : Subgroup (TreeAut X)} (h : IsBranch G) :
    IsWeaklyBranch G := by
  refine ⟨h.isLevelTransitive, fun n hbot ↦ ?_⟩
  have hsub : (levelRigidStabilizer G n).subgroupOf G = ⊥ := by
    rw [hbot, Subgroup.bot_subgroupOf]
  have hfi : (⊥ : Subgroup G).FiniteIndex :=
    hsub ▸ h.finiteIndex_levelRigidStabilizer_subgroupOf n
  have hfinG : Finite G :=
    (Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr ⟨inferInstance, hfi⟩
  exact h.infinite.false

end BranchAndWeaklyBranch

/-! ### 4. Weakly Regular Branch Groups and Self-Similar Regular Branch Criteria -/

section WeaklyRegularBranch

variable {X : Type*}

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is weakly regular branch over $K \le \mathrm{Aut}(X^*)$ if
$G$ is level-transitive, $K \le G$ is nontrivial ($K \neq \bot$), and
$\psi_1^{-1}(K^X) \le K$. -/
def IsWeaklyRegularBranchOver (G K : Subgroup (TreeAut X)) : Prop :=
  IsLevelTransitive G ∧ K ≤ G ∧ K ≠ ⊥ ∧ branchingProduct K ≤ K

/-- Definitional unfolding of `TreeAut.IsWeaklyRegularBranchOver G K`. -/
theorem isWeaklyRegularBranchOver_def (G K : Subgroup (TreeAut X)) :
    IsWeaklyRegularBranchOver G K =
      (IsLevelTransitive G ∧ K ≤ G ∧ K ≠ ⊥ ∧ branchingProduct K ≤ K) := rfl

/-- Characterization of `TreeAut.IsWeaklyRegularBranchOver G K`. -/
@[simp, grind =]
theorem isWeaklyRegularBranchOver_iff {G K : Subgroup (TreeAut X)} :
    IsWeaklyRegularBranchOver G K ↔
      IsLevelTransitive G ∧ K ≤ G ∧ K ≠ ⊥ ∧ branchingProduct K ≤ K := Iff.rfl

/-- A group weakly regular branch over `K` is level-transitive. -/
theorem IsWeaklyRegularBranchOver.isLevelTransitive {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) : IsLevelTransitive G := h.1

/-- The branching subgroup `K` is contained in `G`. -/
theorem IsWeaklyRegularBranchOver.le {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) : K ≤ G := h.2.1

/-- The branching subgroup `K` is nontrivial (`K ≠ ⊥`). -/
theorem IsWeaklyRegularBranchOver.ne_bot {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) : K ≠ ⊥ := h.2.2.1

/-- `branchingProduct K` is contained in `K`. -/
theorem IsWeaklyRegularBranchOver.branchingProduct_le {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) : branchingProduct K ≤ K := h.2.2.2

/-- If $G$ is weakly regular branch over $K$, then $\iota_v(k) \in K$ for all $v \in X^*$ and
$k \in K$. -/
theorem IsWeaklyRegularBranchOver.rigidLift_mem {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) (v : List X) {k : TreeAut X} (hk : k ∈ K) :
    rigidLift v k ∈ K :=
  rigidLift_mem_of_branchingProduct_le h.branchingProduct_le v hk

/-- If $G$ is weakly regular branch over $K$, then $K \le S_G(v)$ for every $v \in X^*$. -/
theorem IsWeaklyRegularBranchOver.le_rigidSectionSubgroup {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) (v : List X) : K ≤ rigidSectionSubgroup G v := by
  rw [rigidSectionSubgroup_eq_comap]
  exact fun _ hk ↦ h.le (h.rigidLift_mem v hk)

/-- When $K \le G$, the inclusion $\psi_1^{-1}(K^X) \le K \cap \mathrm{St}_G(1)$ is equivalent to
$\psi_1^{-1}(K^X) \le K$. -/
theorem branchingProduct_le_inf_levelStabilizer_iff {G K : Subgroup (TreeAut X)} (hKG : K ≤ G) :
    branchingProduct K ≤ K ⊓ levelStabilizer G 1 ↔ branchingProduct K ≤ K :=
  ⟨fun h ↦ h.trans inf_le_left, fun h ↦ le_inf h <| by
    rw [levelStabilizer_eq_inf_top]
    exact le_inf (h.trans hKG) (branchingProduct_le_levelStabilizer_one K)⟩

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is a weakly regular branch group if it is weakly regular
branch over some subgroup $K \le G$. -/
def IsWeaklyRegularBranch (G : Subgroup (TreeAut X)) : Prop :=
  ∃ K : Subgroup (TreeAut X), IsWeaklyRegularBranchOver G K

/-- Definitional unfolding of `TreeAut.IsWeaklyRegularBranch G`. -/
theorem isWeaklyRegularBranch_def (G : Subgroup (TreeAut X)) :
    IsWeaklyRegularBranch G = ∃ K : Subgroup (TreeAut X), IsWeaklyRegularBranchOver G K := rfl

/-- Characterization of `TreeAut.IsWeaklyRegularBranch G`. -/
@[simp, grind =]
theorem isWeaklyRegularBranch_iff {G : Subgroup (TreeAut X)} :
    IsWeaklyRegularBranch G ↔ ∃ K : Subgroup (TreeAut X), IsWeaklyRegularBranchOver G K := Iff.rfl

/-- Witnessing `IsWeaklyRegularBranchOver G K` implies `IsWeaklyRegularBranch G`. -/
theorem IsWeaklyRegularBranchOver.isWeaklyRegularBranch {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) : IsWeaklyRegularBranch G := ⟨K, h⟩

/-- Over a nontrivial alphabet $X$, if $G$ is regular branch over $K$, then $G$ is weakly regular
branch over $K$. -/
theorem IsRegularBranchOver.isWeaklyRegularBranchOver [Nontrivial X]
    {G K : Subgroup (TreeAut X)} (h : IsRegularBranchOver G K) :
    IsWeaklyRegularBranchOver G K := by
  refine ⟨h.isLevelTransitive, h.le, fun hbot ↦ ?_, h.branchingProduct_le⟩
  have : Infinite K := h.infinite_right
  rw [hbot] at this
  exact not_finite (⊥ : Subgroup (TreeAut X))

/-- Over a nontrivial alphabet $X$, every regular branch group is weakly regular branch. -/
theorem IsRegularBranch.isWeaklyRegularBranch [Nontrivial X] {G : Subgroup (TreeAut X)}
    (h : IsRegularBranch G) : IsWeaklyRegularBranch G := by
  obtain ⟨K, hK⟩ := h
  exact ⟨K, hK.isWeaklyRegularBranchOver⟩

/-- Every group $G$ that is weakly regular branch over $K$ is a weakly branch group. -/
theorem IsWeaklyRegularBranchOver.isWeaklyBranch {G K : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranchOver G K) : IsWeaklyBranch G := by
  refine ⟨h.isLevelTransitive, fun n hbot ↦ ?_⟩
  have hex_k : ∃ k ∈ K, k ≠ 1 := by
    by_contra! hall
    exact h.ne_bot (eq_bot_iff.mpr fun k hk ↦ Subgroup.mem_bot.mpr (hall k hk))
  obtain ⟨k, hkK, hkne⟩ := hex_k
  have hex_w : ∃ w : List X, k w ≠ w := by
    by_contra! hfix
    exact hkne (ext hfix)
  obtain ⟨w, hw⟩ := hex_w
  rcases w with _ | ⟨x, _⟩
  · exact hw (apply_nil k)
  · let v : List.Vector X n := ⟨List.replicate n x, List.length_replicate⟩
    have hmem : rigidLift v.toList k ∈ levelRigidStabilizer G n :=
      rigidVertexStabilizer_le_levelRigidStabilizer G v
        ⟨h.le (h.rigidLift_mem v.toList hkK), fun u hu ↦ rigidLift_apply_of_not_prefix hu k⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hkne (rigidLift_injective v.toList (hmem.trans (map_one (rigidLift v.toList)).symm))

/-- Every weakly regular branch group is a weakly branch group. -/
theorem IsWeaklyRegularBranch.isWeaklyBranch {G : Subgroup (TreeAut X)}
    (h : IsWeaklyRegularBranch G) : IsWeaklyBranch G := by
  obtain ⟨_, hK⟩ := h
  exact hK.isWeaklyBranch

private theorem relIndex_geometricProduct_succ_ne_zero [Finite X] {K : Subgroup (TreeAut X)}
    (hidx : (branchingProduct K).relIndex K ≠ 0) (m : ℕ) :
    (geometricProduct K (m + 1)).relIndex (geometricProduct K m) ≠ 0 := by
  classical
  let Km := geometricProduct K m
  let B := (branchingProduct K).subgroupOf K
  have : B.FiniteIndex := ⟨hidx⟩
  have : Finite (K ⧸ B) := Subgroup.finite_quotient_of_finiteIndex
  let e : Km →* (List.Vector X m → K) := (geometricProductMulEquiv K m).toMonoidHom
  let P : Subgroup (List.Vector X m → K) := Subgroup.pi Set.univ fun _ ↦ B
  have hcomap : P.comap e = (geometricProduct K (m + 1)).subgroupOf Km := by
    ext g
    rw [Subgroup.mem_comap, Subgroup.mem_pi, Subgroup.mem_subgroupOf,
      geometricProduct_add K m 1, geometricProduct_one_eq_branchingProduct,
      mem_geometricProduct_iff]
    exact ⟨fun h ↦ ⟨g.property.1, fun v ↦ h v (Set.mem_univ v)⟩, fun h v _ ↦ h.2 v⟩
  let q : Km ⧸ (geometricProduct K (m + 1)).subgroupOf Km → (List.Vector X m → K ⧸ B) :=
    Quotient.lift (fun g v ↦ QuotientGroup.mk (e g v)) fun g₁ g₂ hrel ↦ funext fun v ↦ by
      have hrel' : g₁⁻¹ * g₂ ∈ (geometricProduct K (m + 1)).subgroupOf Km :=
        QuotientGroup.leftRel_apply.mp hrel
      rw [← hcomap, Subgroup.mem_comap, Subgroup.mem_pi] at hrel'
      exact QuotientGroup.eq.mpr (by simpa [map_mul, map_inv] using hrel' v (Set.mem_univ v))
  have hq_inj : Function.Injective q := by
    intro x y hxy
    obtain ⟨g₁, rfl⟩ := Quotient.exists_rep x
    obtain ⟨g₂, rfl⟩ := Quotient.exists_rep y
    refine Quotient.sound' (QuotientGroup.leftRel_apply.mpr ?_)
    rw [← hcomap, Subgroup.mem_comap, Subgroup.mem_pi]
    intro v _
    have hv := QuotientGroup.eq.mp (congrFun hxy v)
    simpa [map_mul, map_inv] using hv
  have : Finite (List.Vector X m → K ⧸ B) := Pi.finite
  have : Finite (Km ⧸ (geometricProduct K (m + 1)).subgroupOf Km) :=
    Finite.of_injective q hq_inj
  have : ((geometricProduct K (m + 1)).subgroupOf Km).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  exact Subgroup.FiniteIndex.index_ne_zero

/-- Over a finite alphabet $X$, every group $G$ that is regular branch over $K$ is a branch
group. -/
theorem IsRegularBranchOver.isBranch [Finite X] {G K : Subgroup (TreeAut X)}
    (h : IsRegularBranchOver G K) : IsBranch G := by
  refine ⟨h.isLevelTransitive, fun n ↦ ?_⟩
  have hgeo_idx : ∀ m : ℕ, (geometricProduct K m).relIndex G ≠ 0 := fun m ↦ by
    induction m with
    | zero => simpa using h.relIndex_ne_zero
    | succ m ih =>
      have hle_succ : geometricProduct K (m + 1) ≤ geometricProduct K m := by
        rw [geometricProduct_add K m 1, geometricProduct_one_eq_branchingProduct]
        exact geometricProduct_mono h.branchingProduct_le m
      have hle_G : geometricProduct K m ≤ G :=
        (geometricProduct_le_of_branchingProduct_le h.branchingProduct_le m).trans h.le
      rw [← Subgroup.relIndex_mul_relIndex (geometricProduct K (m + 1)) (geometricProduct K m) G
        hle_succ hle_G]
      exact mul_ne_zero
        (relIndex_geometricProduct_succ_ne_zero h.relIndex_branchingProduct_ne_zero m) ih
  have hgeo_le : geometricProduct K n ≤ levelRigidStabilizer G n := fun g hg ↦ by
    rw [mem_geometricProduct_iff] at hg
    exact mem_levelRigidStabilizer_iff.mpr ⟨hg.1, fun v ↦
      rigidSectionSubgroup_mono h.le v.toList (h.le_rigidSectionSubgroup v.toList (hg.2 v))⟩
  have hgeo_n := hgeo_idx n
  rw [← Subgroup.relIndex_mul_relIndex (geometricProduct K n) (levelRigidStabilizer G n) G
    hgeo_le (levelRigidStabilizer_le G n)] at hgeo_n
  exact right_ne_zero_of_mul hgeo_n

/-- Over a finite alphabet $X$, every regular branch group is a branch group. -/
theorem IsRegularBranch.isBranch [Finite X] {G : Subgroup (TreeAut X)}
    (h : IsRegularBranch G) : IsBranch G := by
  obtain ⟨_, hK⟩ := h
  exact hK.isBranch

/-- Over a finite alphabet $X$, when $G$ is self-similar and $K$ is normal inside $G$, the
condition `[K : branchingProduct K] ≠ 0` in `IsRegularBranchOver G K` follows automatically from
`K.relIndex G ≠ 0` and `branchingProduct K ≤ K`. -/
theorem isRegularBranchOver_iff_of_isSelfSimilar [Finite X] {G K : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (hNorm : (K.subgroupOf G).Normal) :
    IsRegularBranchOver G K ↔
      IsLevelTransitive G ∧ K ≤ G ∧ K.relIndex G ≠ 0 ∧ branchingProduct K ≤ K := by
  refine ⟨fun h ↦ ⟨h.isLevelTransitive, h.le, h.relIndex_ne_zero, h.branchingProduct_le⟩,
    fun ⟨htr, hKG, hidx, hbp⟩ ↦ ⟨htr, hKG, hNorm, hidx, hbp, ?_⟩⟩
  have hgeo := relIndex_geometricProduct_ne_zero hG hidx 1
  rw [geometricProduct_one_eq_branchingProduct,
    ← Subgroup.relIndex_mul_relIndex (branchingProduct K) K G hbp hKG] at hgeo
  exact left_ne_zero_of_mul hgeo

end WeaklyRegularBranch

/-! ### 5. Fractal Groups, Albizuri's Criterion, and Benchmark Witnesses -/

section FractalGroups

variable {X : Type*}

/-- For a self-similar subgroup $G$, every vertex-stabilizer section subgroup
$\{g|_v \mid g \in \mathrm{St}_G(v)\}$ is contained in $G$. -/
theorem IsSelfSimilar.vertexStabilizerSectionSubgroup_le {G : Subgroup (TreeAut X)}
    (hG : IsSelfSimilar G) (v : List X) : vertexStabilizerSectionSubgroup G v ≤ G := fun _ hk ↦ by
  obtain ⟨g, hg, rfl⟩ := mem_vertexStabilizerSectionSubgroup_iff.mp hk
  exact hG g hg.1 v

/-- Conjugation equivariance of vertex-stabilizer section subgroups for $h \in G$:
$\{g|_{h(v)} \mid g \in \mathrm{St}_G(h(v))\} =
h|_v\,\{g|_v \mid g \in \mathrm{St}_G(v)\}\,(h|_v)^{-1}$. -/
theorem vertexStabilizerSectionSubgroup_apply_eq_map_conj {G : Subgroup (TreeAut X)}
    {h : TreeAut X} (hh : h ∈ G) (v : List X) :
    vertexStabilizerSectionSubgroup G (h v) =
      (vertexStabilizerSectionSubgroup G v).map (MulAut.conj (h.restrict v)).toMonoidHom := by
  have hle : ∀ {t : TreeAut X}, t ∈ G → ∀ u : List X,
      (vertexStabilizerSectionSubgroup G u).map (MulAut.conj (t.restrict u)).toMonoidHom ≤
        vertexStabilizerSectionSubgroup G (t u) := fun {t} ht u ↦ by
    rintro _ ⟨k, hk, rfl⟩
    obtain ⟨s, hs, rfl⟩ := mem_vertexStabilizerSectionSubgroup_iff.mp hk
    refine mem_vertexStabilizerSectionSubgroup_iff.mpr ⟨t * s * t⁻¹,
      ⟨G.mul_mem (G.mul_mem ht hs.1) (G.inv_mem ht),
        by rw [mul_apply, mul_apply, inv_apply_self, hs.2]⟩, ?_⟩
    rw [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, restrict_mul, restrict_mul, restrict_inv,
      inv_apply_self, hs.2]
  refine le_antisymm (fun k hk ↦ ?_) (hle hh v)
  have hk' : (h.restrict v)⁻¹ * k * h.restrict v ∈ vertexStabilizerSectionSubgroup G v := by
    have hmem : h⁻¹.restrict (h v) * k * (h⁻¹.restrict (h v))⁻¹ ∈
        (vertexStabilizerSectionSubgroup G (h v)).map
          (MulAut.conj (h⁻¹.restrict (h v))).toMonoidHom := ⟨k, hk, rfl⟩
    have hv_eq : h⁻¹ (h v) = v := inv_apply_self h v
    have hsec := hv_eq ▸ hle (G.inv_mem hh) (h v) hmem
    rwa [restrict_inv, inv_apply_self, inv_inv] at hsec
  exact ⟨(h.restrict v)⁻¹ * k * h.restrict v, hk', by simp [MulAut.conj_apply, mul_assoc]⟩

/-- A subgroup $G \le \mathrm{Aut}(X^*)$ is fractal if $G$ is self-similar and
$\{g|_v \mid g \in \mathrm{St}_G(v)\} = G$ for every vertex $v \in X^*$. -/
def IsFractal (G : Subgroup (TreeAut X)) : Prop :=
  IsSelfSimilar G ∧ ∀ v : List X, vertexStabilizerSectionSubgroup G v = G

/-- Definitional unfolding of `TreeAut.IsFractal G`. -/
theorem isFractal_def (G : Subgroup (TreeAut X)) :
    IsFractal G = (IsSelfSimilar G ∧ ∀ v : List X, vertexStabilizerSectionSubgroup G v = G) := rfl

/-- Characterization of `TreeAut.IsFractal G`. -/
@[simp, grind =]
theorem isFractal_iff {G : Subgroup (TreeAut X)} :
    IsFractal G ↔ IsSelfSimilar G ∧ ∀ v : List X, vertexStabilizerSectionSubgroup G v = G :=
  Iff.rfl

/-- Every fractal subgroup of `TreeAut X` is self-similar. -/
theorem IsFractal.isSelfSimilar {G : Subgroup (TreeAut X)} (h : IsFractal G) :
    IsSelfSimilar G := h.1

/-- In a fractal subgroup `G`, `vertexStabilizerSectionSubgroup G v = G` at every vertex `v`. -/
theorem IsFractal.vertexStabilizerSectionSubgroup_eq {G : Subgroup (TreeAut X)} (h : IsFractal G)
    (v : List X) : vertexStabilizerSectionSubgroup G v = G := h.2 v

/-- Pointwise section-surjectivity characterization of `TreeAut.IsFractal`. -/
theorem isFractal_iff_forall_exists_mem_vertexStabilizer {G : Subgroup (TreeAut X)} :
    IsFractal G ↔
      IsSelfSimilar G ∧ ∀ (v : List X), ∀ h ∈ G, ∃ g ∈ vertexStabilizer G v, g.restrict v = h := by
  rw [isFractal_iff]
  refine and_congr_right fun hss ↦ forall_congr' fun v ↦ ?_
  refine ⟨fun heq h hh ↦ ?_, fun hsurj ↦ le_antisymm (hss.vertexStabilizerSectionSubgroup_le v)
    fun h hh ↦ mem_vertexStabilizerSectionSubgroup_iff.mpr (hsurj h hh)⟩
  rw [← heq, mem_vertexStabilizerSectionSubgroup_iff] at hh
  exact hh

/-- Single-letter characterization of `TreeAut.IsFractal`: a self-similar subgroup $G$ is fractal
if and only if $\{g|_{[x]} \mid g \in \mathrm{St}_G([x])\} = G$ for every $x \in X$. -/
theorem isFractal_iff_forall_singleton {G : Subgroup (TreeAut X)} :
    IsFractal G ↔ IsSelfSimilar G ∧ ∀ x : X, vertexStabilizerSectionSubgroup G [x] = G := by
  rw [isFractal_iff_forall_exists_mem_vertexStabilizer]
  refine and_congr_right fun hss ↦ ⟨fun h x ↦ le_antisymm
    (hss.vertexStabilizerSectionSubgroup_le [x])
    fun k hk ↦ mem_vertexStabilizerSectionSubgroup_iff.mpr (h [x] k hk), fun h1 v ↦ ?_⟩
  induction v with
  | nil => exact fun k hk ↦ ⟨k, ⟨hk, apply_nil k⟩, restrict_nil k⟩
  | cons x w ih =>
    intro k hk
    obtain ⟨g₁, ⟨hg₁G, hg₁w⟩, rfl⟩ := ih k hk
    have hg₁_mem : g₁ ∈ vertexStabilizerSectionSubgroup G [x] := (h1 x).symm ▸ hg₁G
    obtain ⟨g, ⟨hgG, hgx⟩, hgx_sec⟩ := mem_vertexStabilizerSectionSubgroup_iff.mp hg₁_mem
    refine ⟨g, ⟨hgG, ?_⟩, ?_⟩
    · rw [← List.singleton_append, apply_append, hgx, hgx_sec, hg₁w, List.singleton_append]
    · rw [← List.singleton_append, restrict_append, hgx_sec]

/-- **Albizuri's first-level fractality criterion**: if $G \le \mathrm{Aut}(X^*)$ is self-similar,
acts transitively on level $1$, and $\{g|_{[x_0]} \mid g \in \mathrm{St}_G([x_0])\} = G$ at a
single letter $x_0 \in X$, then $G$ is fractal. -/
theorem isFractal_of_actsTransitivelyOnLevel_one {G : Subgroup (TreeAut X)}
    (hss : IsSelfSimilar G) (htr : ActsTransitivelyOnLevel G 1) {x₀ : X}
    (hx₀ : vertexStabilizerSectionSubgroup G [x₀] = G) : IsFractal G := by
  rw [isFractal_iff_forall_singleton]
  refine ⟨hss, fun x ↦ ?_⟩
  obtain ⟨⟨_, t, htG, rfl⟩, htx₀⟩ :=
    ((actsTransitivelyOnLevel_one_iff_map_firstLevelHom G).mp htr).exists_smul_eq x₀ x
  have hlist : t [x₀] = [x] := by
    rw [apply_singleton]
    exact congrArg (· :: []) htx₀
  rw [← hlist, vertexStabilizerSectionSubgroup_apply_eq_map_conj htG [x₀], hx₀]
  refine le_antisymm ?_ fun k hk ↦ ?_
  · rintro _ ⟨k, hk, rfl⟩
    exact G.mul_mem (G.mul_mem (hss t htG [x₀]) hk) (G.inv_mem (hss t htG [x₀]))
  · refine ⟨(t.restrict [x₀])⁻¹ * k * t.restrict [x₀],
      G.mul_mem (G.mul_mem (G.inv_mem (hss t htG [x₀])) hk) (hss t htG [x₀]), ?_⟩
    simp [MulAut.conj_apply, mul_assoc]

/-- Every fractal subgroup $G \le \mathrm{Aut}(X^*)$ that acts transitively on level $1$ is
level-transitive. -/
theorem IsFractal.isLevelTransitive_of_actsTransitivelyOnLevel_one {G : Subgroup (TreeAut X)}
    (hf : IsFractal G) (htr : ActsTransitivelyOnLevel G 1) : IsLevelTransitive G := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    intro n
    induction n with
    | zero => exact actsTransitivelyOnLevel_zero G
    | succ n ih =>
      let v : List.Vector X n := ⟨List.replicate n x₀, List.length_replicate⟩
      rw [actsTransitivelyOnLevel_succ_iff ih v, hf.vertexStabilizerSectionSubgroup_eq]
      exact htr
  · rw [not_nonempty_iff] at hX
    intro n
    rcases n with _ | n
    · exact actsTransitivelyOnLevel_zero G
    · exact ⟨fun u ↦ (hX.false u.head).elim⟩

/-- **Albizuri's Proposition (2016)**: if a self-similar subgroup $G \le \mathrm{Aut}(X^*)$ acts
transitively on level $1$ and satisfies $\{g|_{[x_0]} \mid g \in \mathrm{St}_G([x_0])\} = G$ for
some $x_0 \in X$, then $G$ is both fractal and level-transitive. -/
theorem isFractal_and_isLevelTransitive_of_actsTransitivelyOnLevel_one {G : Subgroup (TreeAut X)}
    (hss : IsSelfSimilar G) (htr : ActsTransitivelyOnLevel G 1) {x₀ : X}
    (hx₀ : vertexStabilizerSectionSubgroup G [x₀] = G) :
    IsFractal G ∧ IsLevelTransitive G := by
  have hf : IsFractal G := isFractal_of_actsTransitivelyOnLevel_one hss htr hx₀
  exact ⟨hf, hf.isLevelTransitive_of_actsTransitivelyOnLevel_one htr⟩

/-- The full rooted tree automorphism group $\mathrm{Aut}(X^*)$ is fractal over any alphabet
$X$. -/
theorem isFractal_top : IsFractal (⊤ : Subgroup (TreeAut X)) :=
  isFractal_iff_forall_exists_mem_vertexStabilizer.mpr
    ⟨isSelfSimilar_top, fun v h _ ↦
      ⟨rigidLift v h, ⟨Subgroup.mem_top _, rigidLift_apply_self v h⟩,
        restrict_rigidLift_self v h⟩⟩

/-- Over a finite alphabet $X$, the full rooted tree automorphism group $\mathrm{Aut}(X^*)$ is a
branch group. -/
theorem isBranch_top [Finite X] : IsBranch (⊤ : Subgroup (TreeAut X)) :=
  isRegularBranchOver_top.isBranch

/-- Over a nontrivial alphabet $X$, $\bot \le \mathrm{Aut}(X^*)$ is not weakly branch. -/
theorem not_isWeaklyBranch_bot [Nontrivial X] :
    ¬ IsWeaklyBranch (⊥ : Subgroup (TreeAut X)) :=
  fun h ↦ not_isLevelTransitive_bot h.isLevelTransitive

namespace Fin2

/-- On the binary tree, the cyclic subgroup $\langle \tau \rangle$ generated by `Fin2.odometer` is
fractal. -/
theorem isFractal_zpowers_odometer : IsFractal (Subgroup.zpowers odometer) := by
  refine isFractal_of_actsTransitivelyOnLevel_one isSelfSimilar_zpowers_odometer
    (isSphericallyTransitive_odometer 1) (x₀ := (0 : Fin 2)) ?_
  refine le_antisymm (isSelfSimilar_zpowers_odometer.vertexStabilizerSectionSubgroup_le [0]) ?_
  rw [Subgroup.zpowers_le, mem_vertexStabilizerSectionSubgroup_iff]
  refine ⟨odometer ^ (2 : ℤ), ⟨Subgroup.zpow_mem _ (Subgroup.mem_zpowers odometer) 2, ?_⟩, ?_⟩
  · simpa using odometer_zpow_two_mul_cons 1 0 []
  · refine ((eq_restrict_iff (odometer ^ (2 : ℤ)) [0]).mpr fun w ↦ ?_).symm
    change (odometer ^ (2 * (1 : ℤ))) (0 :: w) = (odometer ^ (2 * (1 : ℤ))) [0] ++ odometer w
    rw [odometer_zpow_two_mul_cons, odometer_zpow_two_mul_cons, zpow_one, apply_nil]
    rfl

/-- On the binary tree, the rigid vertex stabilizer of `[0]` in `Subgroup.zpowers Fin2.odometer` is
trivial. -/
theorem rigidVertexStabilizer_zpowers_odometer_singleton_zero :
    rigidVertexStabilizer (Subgroup.zpowers odometer) [0] = ⊥ := by
  rw [eq_bot_iff]
  intro g ⟨hg, hfix⟩
  rw [Subgroup.mem_bot]
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have h1 : ∀ w : List (Fin 2), (odometer ^ k) (1 :: w) = 1 :: w := fun w ↦
    hfix (1 :: w) (by simp)
  set q := k / 2
  have hmod : k = 2 * q ∨ k = 2 * q + 1 := by omega
  rcases hmod with h_even | h_odd
  · have hq_eq : odometer ^ q = 1 := by
      ext1 w
      have hw := h1 w
      rw [h_even, odometer_zpow_two_mul_cons, List.cons.injEq] at hw
      exact hw.2
    rw [h_even, mul_comm, zpow_mul, hq_eq, one_zpow]
  · exfalso
    have hnil := h1 []
    rw [h_odd, zpow_add, zpow_one, mul_apply, odometer_one_cons, apply_nil,
      odometer_zpow_two_mul_cons] at hnil
    simp at hnil

/-- On the binary tree, `Subgroup.zpowers Fin2.odometer` is fractal and level-transitive, yet not
weakly branch (and hence not branch). -/
theorem not_isWeaklyBranch_zpowers_odometer : ¬ IsWeaklyBranch (Subgroup.zpowers odometer) :=
  fun h ↦ h.rigidVertexStabilizer_ne_bot [0] rigidVertexStabilizer_zpowers_odometer_singleton_zero

/-- On the binary tree, `Subgroup.zpowers Fin2.odometer` is not a branch group. -/
theorem not_isBranch_zpowers_odometer : ¬ IsBranch (Subgroup.zpowers odometer) :=
  fun h ↦ not_isWeaklyBranch_zpowers_odometer h.isWeaklyBranch

end Fin2

end FractalGroups

end TreeAut
