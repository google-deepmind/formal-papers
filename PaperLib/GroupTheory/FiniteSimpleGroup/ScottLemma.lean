module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle

/-!
# Coordinate Factors, Automorphism Permutations, and Scott's Lemma

This module develops (under standard Lean axioms) structural group theory for finite direct powers
`Fin k → T` of a
nonabelian simple group $T$:

1. **Coordinate-factor rigidity**: every minimal normal subgroup of `Fin k → T` is a single
   coordinate factor `(MonoidHom.mulSingle _ i).range`, coordinate factors are pairwise distinct,
   and `(Fin k₁ → T₁) ≃* (Fin k₂ → T₂)` forces `k₁ = k₂`.
2. **Automorphism and conjugation permutation actions**: every automorphism of `Fin k → T`
   permutes the coordinate factors (`MulAut.coordPermHom`) and acts on each coordinate by a
   canonical automorphism (`MulAut.coordAut`). For a normal subgroup $M \trianglelefteq G$ with
   $e \colon M \simeq^* (\mathrm{Fin}(k) \to T)$, conjugation induces `Subgroup.coordPermHom e`
   and `Subgroup.coordConjAut e`, acting transitively on `Fin k` whenever $M$ is minimal normal.
3. **Goursat's lemma, pairwise-surjective rigidity, and Scott's lemma**: every subdirect product
   of two nonabelian simple groups is either full or the graph of an isomorphism; every subgroup
   of `Fin m → T` with surjective pairwise projections is `⊤`; every subdirect product
   $D \le (\mathrm{Fin}(k) \to T)$ is the exact direct product of full diagonals on the classes
   of a canonical equivalence relation on `Fin k`; and every full diagonal subgroup ($k \ge 2$)
   is self-normalizing in `Fin k → T`.

## Main declarations

- `Subgroup.coordFactor_isMinimalNormal`, `Subgroup.eq_coordFactor_of_isMinimalNormal_finPi`,
  `Subgroup.coordFactor_injective_finPi`, `MulEquiv.eq_of_finPi_mulEquiv_finPi`:
  minimal normal subgroups and rank rigidity of direct powers of nonabelian simple groups.
- `MulAut.coordPermHom`, `MulAut.coordAut`, `Subgroup.coordPermHom`, `Subgroup.coordConjAut`,
  `Subgroup.isPretransitive_coordPermHom_range`: permutation and coordinate-automorphism actions.
- `Subgroup.eq_top_or_exists_mulEquiv_of_subdirect_prod`,
  `Subgroup.eq_top_of_surjective_pair_finPi`, `Subgroup.exists_setoid_diagonal_of_surjective_eval`,
  `Subgroup.normalizer_fullDiagonal_eq_self`: Goursat's lemma, Scott's lemma, and diagonal
  self-normalization.
-/

@[expose] public section

/-! ### 1. Coordinate-factor rigidity for direct powers of nonabelian simple groups -/

namespace Subgroup

section CoordFactorRigidity

variable {T : Type*} [Group T] [hT : Group.IsNonabelianSimple T]

omit hT in
private lemma coordFactor_normal {k : ℕ} (i : Fin k) :
    ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range).Normal := ⟨by
  rintro _ ⟨t, rfl⟩ g
  refine ⟨g i * t * (g i)⁻¹, funext fun j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]⟩

private noncomputable def coordFactorEquiv {k : ℕ} (i : Fin k) :
    T ≃* (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range :=
  MulEquiv.ofBijective (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).rangeRestrict
    ⟨fun _ _ h ↦ by simpa using congrFun (congrArg Subtype.val h) i,
     fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩

/-- Each coordinate factor `(MonoidHom.mulSingle _ i).range` is minimal normal in `Fin k → T`
for nonabelian simple $T$. -/
theorem coordFactor_isMinimalNormal {k : ℕ} (i : Fin k) :
    PaperLib.Subgroup.IsMinimalNormal (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range := by
  let L : Subgroup (Fin k → T) := (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range
  have hLnorm : L.Normal := coordFactor_normal i
  have hLne : L ≠ ⊥ := fun hb ↦ by
    have : Nontrivial T := hT.toIsSimpleGroup.toNontrivial
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have hm : MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t ∈ L := ⟨t, rfl⟩
    rw [hb, Subgroup.mem_bot] at hm
    exact ht (by simpa using congrFun hm i)
  have hLsim : IsSimpleGroup L := (coordFactorEquiv i).symm.isSimpleGroup
  refine ⟨hLnorm, hLne, fun K hK hKL ↦ ?_⟩
  have : (K.subgroupOf L).Normal := Subgroup.normal_subgroupOf
  rcases hLsim.eq_bot_or_eq_top_of_normal (K.subgroupOf L) with hbot | htop
  · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
    have hm : (⟨x, hKL hx⟩ : L) ∈ K.subgroupOf L := hx
    rw [hbot, Subgroup.mem_bot] at hm
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)
  · refine Or.inr (le_antisymm hKL fun x hx ↦ ?_)
    have hm : (⟨x, hx⟩ : L) ∈ K.subgroupOf L := htop.symm ▸ Subgroup.mem_top _
    exact hm

/-- Every minimal normal subgroup of `Fin k → T` ($T$ nonabelian simple) is a coordinate factor
`(MonoidHom.mulSingle _ i).range`. -/
theorem eq_coordFactor_of_isMinimalNormal_finPi {k : ℕ} {M : Subgroup (Fin k → T)}
    (hM : PaperLib.Subgroup.IsMinimalNormal M) :
    ∃ i : Fin k, M = (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range := by
  have := hM.normal
  obtain ⟨⟨f, hfM⟩, hf1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM.ne_bot
  have hex : ∃ i : Fin k, f i ≠ 1 := by
    by_contra h; push Not at h; exact hf1 (Subtype.ext (funext h))
  obtain ⟨i, hfi⟩ := hex
  let L : Subgroup (Fin k → T) := (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range
  have hLnorm : L.Normal := coordFactor_normal i
  have hLsim : IsSimpleGroup L := (coordFactorEquiv i).symm.isSimpleGroup
  have : (M ⊓ L).Normal := Subgroup.normal_inf_normal M L
  have : ((M ⊓ L).subgroupOf L).Normal := Subgroup.normal_subgroupOf
  rcases hLsim.eq_bot_or_eq_top_of_normal ((M ⊓ L).subgroupOf L) with hbot | htop
  · exfalso
    have hinf_bot : M ⊓ L = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have hm : (⟨x, hx.2⟩ : L) ∈ (M ⊓ L).subgroupOf L := hx
      rw [hbot, Subgroup.mem_bot] at hm
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)
    have hcomm : ∀ t : T, f i * t = t * f i := fun t ↦ by
      let y : Fin k → T := MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t
      have hyL : y ∈ L := ⟨t, rfl⟩
      have hcomm1 : f * y * f⁻¹ * y⁻¹ ∈ M ⊓ L := ⟨by
        have h1 : y * f⁻¹ * y⁻¹ ∈ M := hM.normal.conj_mem f⁻¹ (M.inv_mem hfM) y
        simpa [mul_assoc] using M.mul_mem hfM h1,
        L.mul_mem (hLnorm.conj_mem y hyL f) (L.inv_mem hyL)⟩
      rw [hinf_bot, Subgroup.mem_bot] at hcomm1
      have hi := congrFun hcomm1 i
      simp only [Pi.mul_apply, Pi.inv_apply, Pi.one_apply, y,
        MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at hi
      exact eq_of_mul_inv_eq_one (by simpa [mul_assoc] using hi)
    have hZ : f i ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun t ↦ (hcomm t).symm
    rw [hT.center_eq_bot, Subgroup.mem_bot] at hZ
    exact hfi hZ
  · have hLM : L ≤ M := fun x hx ↦ by
      have hm : (⟨x, hx⟩ : L) ∈ (M ⊓ L).subgroupOf L := htop.symm ▸ Subgroup.mem_top _
      exact hm.1
    exact ⟨i, ((hM.eq_bot_or_eq_self hLnorm hLM).resolve_left
      (coordFactor_isMinimalNormal i).ne_bot).symm⟩

/-- Distinct indices give distinct coordinate factors in `Fin k → T` ($T$ nonabelian simple). -/
theorem coordFactor_injective_finPi {k : ℕ} :
    Function.Injective (fun i : Fin k ↦ (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range) := by
  intro i j hij
  by_contra hne
  have : Nontrivial T := hT.toIsSimpleGroup.toNontrivial
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  dsimp only at hij
  have hm : MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t ∈
      (MonoidHom.mulSingle (fun _ : Fin k ↦ T) j).range := by
    rw [← hij]; exact ⟨t, rfl⟩
  obtain ⟨u, hu⟩ := hm
  have hi := congrFun hu i
  simp [hne] at hi
  exact ht hi.symm

end CoordFactorRigidity

end Subgroup

/-- Direct-power rank rigidity: `(Fin k₁ → T₁) ≃* (Fin k₂ → T₂)` forces `k₁ = k₂` whenever
$T_1, T_2$ are nonabelian simple groups. -/
theorem MulEquiv.eq_of_finPi_mulEquiv_finPi {T₁ T₂ : Type*} [Group T₁] [Group T₂]
    [Group.IsNonabelianSimple T₁] [Group.IsNonabelianSimple T₂]
    {k₁ k₂ : ℕ} (e : (Fin k₁ → T₁) ≃* (Fin k₂ → T₂)) : k₁ = k₂ := by
  let f : Fin k₁ → Fin k₂ := fun i ↦
    (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv e)).choose
  have hf_spec : ∀ i : Fin k₁,
      ((MonoidHom.mulSingle (fun _ : Fin k₁ ↦ T₁) i).range).map e.toMonoidHom =
        (MonoidHom.mulSingle (fun _ : Fin k₂ ↦ T₂) (f i)).range := fun i ↦
    (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv e)).choose_spec
  have hfinj : Function.Injective f := fun i j hij ↦ by
    have hmap : ((MonoidHom.mulSingle (fun _ : Fin k₁ ↦ T₁) i).range).map e.toMonoidHom =
        ((MonoidHom.mulSingle (fun _ : Fin k₁ ↦ T₁) j).range).map e.toMonoidHom := by
      rw [hf_spec i, hf_spec j, hij]
    exact Subgroup.coordFactor_injective_finPi (Subgroup.map_injective e.injective hmap)
  let g : Fin k₂ → Fin k₁ := fun j ↦
    (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal j).map_mulEquiv e.symm)).choose
  have hg_spec : ∀ j : Fin k₂,
      ((MonoidHom.mulSingle (fun _ : Fin k₂ ↦ T₂) j).range).map e.symm.toMonoidHom =
        (MonoidHom.mulSingle (fun _ : Fin k₁ ↦ T₁) (g j)).range := fun j ↦
    (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal j).map_mulEquiv e.symm)).choose_spec
  have hginj : Function.Injective g := fun i j hij ↦ by
    have hmap : ((MonoidHom.mulSingle (fun _ : Fin k₂ ↦ T₂) i).range).map e.symm.toMonoidHom =
        ((MonoidHom.mulSingle (fun _ : Fin k₂ ↦ T₂) j).range).map e.symm.toMonoidHom := by
      rw [hg_spec i, hg_spec j, hij]
    exact Subgroup.coordFactor_injective_finPi (Subgroup.map_injective e.symm.injective hmap)
  have hle1 : k₁ ≤ k₂ := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hfinj
  have hle2 : k₂ ≤ k₁ := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective g hginj
  omega

/-- Factor isomorphism rigidity: if $k_1 > 0$ and `(Fin k₁ → T₁) ≃* (Fin k₂ → T₂)` for
nonabelian simple groups $T_1, T_2$, then $T_1 \simeq^* T_2$. -/
theorem MulEquiv.nonempty_mulEquiv_of_finPi_mulEquiv_finPi {T₁ T₂ : Type*} [Group T₁] [Group T₂]
    [Group.IsNonabelianSimple T₁] [Group.IsNonabelianSimple T₂]
    {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (e : (Fin k₁ → T₁) ≃* (Fin k₂ → T₂)) :
    Nonempty (T₁ ≃* T₂) := by
  let i₀ : Fin k₁ := ⟨0, hk₁⟩
  obtain ⟨j, hj⟩ := Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
    ((Subgroup.coordFactor_isMinimalNormal i₀).map_mulEquiv e)
  let e₁ : T₁ ≃* (MonoidHom.mulSingle (fun _ : Fin k₁ ↦ T₁) i₀).range :=
    MulEquiv.ofBijective ((MonoidHom.mulSingle (fun _ : Fin k₁ ↦ T₁) i₀).rangeRestrict)
      ⟨fun a b h ↦ by simpa using congrFun (congrArg Subtype.val h) i₀, fun ⟨_, t, ht⟩ ↦
        ⟨t, Subtype.ext ht⟩⟩
  let e₂ : T₂ ≃* (MonoidHom.mulSingle (fun _ : Fin k₂ ↦ T₂) j).range :=
    MulEquiv.ofBijective ((MonoidHom.mulSingle (fun _ : Fin k₂ ↦ T₂) j).rangeRestrict)
      ⟨fun a b h ↦ by simpa using congrFun (congrArg Subtype.val h) j, fun ⟨_, t, ht⟩ ↦
        ⟨t, Subtype.ext ht⟩⟩
  exact ⟨(e₁.trans ((e.subgroupMap _).trans (MulEquiv.subgroupCongr hj))).trans e₂.symm⟩

/-! ### 2. Automorphism and conjugation permutation actions on direct powers -/

namespace MulAut

section CoordAction

variable {T : Type*} [Group T] [hT : Group.IsNonabelianSimple T] {k : ℕ}

/-- Underlying permutation of `Fin k` induced by an automorphism $\alpha \in \mathrm{Aut}(T^k)$
on the $k$ coordinate factors. -/
noncomputable def coordPermEquiv (α : MulAut (Fin k → T)) : Equiv.Perm (Fin k) where
  toFun i := (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
    ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv α)).choose
  invFun i := (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
    ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv α.symm)).choose
  left_inv i := Subgroup.coordFactor_injective_finPi (T := T) <| by
    let j := (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv α)).choose
    let l := (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal j).map_mulEquiv α.symm)).choose
    have h1 : ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range).map (α : _ →* _) =
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) j).range :=
      (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
        ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv α)).choose_spec
    have h2 : ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) j).range).map (α.symm : _ →* _) =
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) l).range :=
      (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
        ((Subgroup.coordFactor_isMinimalNormal j).map_mulEquiv α.symm)).choose_spec
    have h3 : ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range).map
        (α.symm.toMonoidHom.comp α.toMonoidHom) =
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) l).range := by
      rw [← Subgroup.map_map]
      simp only [MulEquiv.toMonoidHom_eq_coe]
      rw [h1]; exact h2
    have hid : α.symm.toMonoidHom.comp α.toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun x ↦ α.symm_apply_apply x
    simpa [hid] using h3.symm
  right_inv i := Subgroup.coordFactor_injective_finPi (T := T) <| by
    let j := (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv α.symm)).choose
    let l := (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
      ((Subgroup.coordFactor_isMinimalNormal j).map_mulEquiv α)).choose
    have h1 : ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range).map (α.symm : _ →* _) =
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) j).range :=
      (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
        ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv α.symm)).choose_spec
    have h2 : ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) j).range).map (α : _ →* _) =
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) l).range :=
      (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
        ((Subgroup.coordFactor_isMinimalNormal j).map_mulEquiv α)).choose_spec
    have h3 : ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range).map
        (α.toMonoidHom.comp α.symm.toMonoidHom) =
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) l).range := by
      rw [← Subgroup.map_map]
      simp only [MulEquiv.toMonoidHom_eq_coe]
      rw [h1]; exact h2
    have hid : α.toMonoidHom.comp α.symm.toMonoidHom = MonoidHom.id _ :=
      MonoidHom.ext fun x ↦ α.apply_symm_apply x
    simpa [hid] using h3.symm

theorem map_coordFactor_coordPermEquiv (α : MulAut (Fin k → T)) (i : Fin k) :
    ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range).map α.toMonoidHom =
      (MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermEquiv α i)).range := by
  rw [MulEquiv.toMonoidHom_eq_coe]
  exact (Subgroup.eq_coordFactor_of_isMinimalNormal_finPi
    ((Subgroup.coordFactor_isMinimalNormal i).map_mulEquiv α)).choose_spec

/-- Canonical homomorphism $\mathrm{Aut}(T^k) \to \mathrm{Sym}(k)$ recording how an automorphism
of `Fin k → T` ($T$ nonabelian simple) permutes the $k$ coordinate factors. -/
noncomputable def coordPermHom : MulAut (Fin k → T) →* Equiv.Perm (Fin k) where
  toFun := coordPermEquiv
  map_one' := Equiv.ext fun i ↦ Subgroup.coordFactor_injective_finPi (T := T) <| by
    have h1 := map_coordFactor_coordPermEquiv (1 : MulAut (Fin k → T)) i
    have hid : (1 : MulAut (Fin k → T)).toMonoidHom = MonoidHom.id _ := MonoidHom.ext fun _ ↦ rfl
    rw [hid, Subgroup.map_id] at h1
    exact h1.symm
  map_mul' α β := Equiv.ext fun i ↦ Subgroup.coordFactor_injective_finPi (T := T) <| by
    have h1 := map_coordFactor_coordPermEquiv β i
    have h2 := map_coordFactor_coordPermEquiv α (coordPermEquiv β i)
    have h3 := map_coordFactor_coordPermEquiv (α * β) i
    rw [← h1, Subgroup.map_map] at h2
    exact h3.symm.trans h2

theorem map_coordFactor_coordPermHom (α : MulAut (Fin k → T)) (i : Fin k) :
    ((MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range).map α.toMonoidHom =
      (MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i)).range :=
  map_coordFactor_coordPermEquiv α i

/-- Coordinate automorphism induced by $\alpha \in \mathrm{Aut}(T^k)$ sending coordinate $i$ to
coordinate `coordPermHom α i`. -/
noncomputable def coordAut (α : MulAut (Fin k → T)) (i : Fin k) : MulAut T where
  toFun t := α (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) (coordPermHom α i)
  invFun t := α.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i) t) i
  left_inv t := by
    have hmem : α (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) ∈
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i)).range := by
      rw [← map_coordFactor_coordPermHom]
      exact ⟨MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t, ⟨t, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    have hu_eq : α (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) (coordPermHom α i) = u := by
      rw [← hu]; simp
    dsimp only
    rw [hu_eq, hu, MulEquiv.symm_apply_apply]
    simp
  right_inv t := by
    have hmem : α.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i) t) ∈
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range := by
      have hmap := map_coordFactor_coordPermHom α.symm (coordPermHom α i)
      have hidx : coordPermHom α.symm (coordPermHom α i) = i := by
        have h1 : coordPermHom α.symm = (coordPermHom α)⁻¹ := map_inv coordPermHom α
        rw [h1]; exact Equiv.symm_apply_apply (coordPermHom α) i
      rw [hidx] at hmap
      rw [← hmap]
      exact ⟨MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i) t, ⟨t, rfl⟩, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    have hu_eq : α.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i) t) i = u := by
      rw [← hu]; simp
    dsimp only
    rw [hu_eq, hu, MulEquiv.apply_symm_apply]
    simp
  map_mul' t₁ t₂ := by simp only [map_mul, Pi.mul_apply]

theorem apply_mulSingle_eq_mulSingle_coordAut (α : MulAut (Fin k → T)) (i : Fin k) (t : T) :
    α (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) =
      MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i) (coordAut α i t) := by
  have hmem : α (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) ∈
      (MonoidHom.mulSingle (fun _ : Fin k ↦ T) (coordPermHom α i)).range := by
    rw [← map_coordFactor_coordPermHom]
    exact ⟨MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t, ⟨t, rfl⟩, rfl⟩
  obtain ⟨u, hu⟩ := hmem
  have hu_eq : coordAut α i t = u := by
    change α (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) (coordPermHom α i) = u
    rw [← hu]; simp
  rw [hu_eq, hu]

/-- Coordinatewise evaluation formula: `α f (coordPermHom α i) = coordAut α i (f i)` for every
`α : MulAut (Fin k → T)`, `f : Fin k → T`, and `i : Fin k`. -/
theorem apply_coordPermHom (α : MulAut (Fin k → T)) (f : Fin k → T) (i : Fin k) :
    α f (coordPermHom α i) = coordAut α i (f i) := by
  let c : Fin k → T := MonoidHom.mulSingle (fun _ : Fin k ↦ T) i (f i)
  let r : Fin k → T := c⁻¹ * f
  have hcr : f = c * r := by simp [r]
  have hri : r i = 1 := by simp [r, c]
  have hr_zero : α r (coordPermHom α i) = 1 := by
    have hcomm : ∀ u : T, α r (coordPermHom α i) * u = u * α r (coordPermHom α i) := fun u ↦ by
      let t : T := (coordAut α i).symm u
      have hrt : r * MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t =
          MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t * r := funext fun j ↦ by
        by_cases hji : j = i
        · subst hji; simp [hri]
        · simp [hji]
      have hα := congrFun (congrArg α hrt) (coordPermHom α i)
      rw [map_mul α r, map_mul α (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t),
        Pi.mul_apply, Pi.mul_apply, apply_mulSingle_eq_mulSingle_coordAut,
        MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at hα
      simpa only [t, MulEquiv.apply_symm_apply] using hα
    have hZ : α r (coordPermHom α i) ∈ Subgroup.center T :=
      Subgroup.mem_center_iff.mpr fun u ↦ (hcomm u).symm
    rwa [hT.center_eq_bot, Subgroup.mem_bot] at hZ
  have h1 : α (c * r) (coordPermHom α i) = α c (coordPermHom α i) := by
    rw [map_mul, Pi.mul_apply, hr_zero, mul_one]
  rw [hcr, h1]
  have hfi : (c * r) i = f i := by rw [← hcr]
  rw [hfi]
  rfl

/-- Inverse-indexed evaluation formula: `α f j = coordAut α ((coordPermHom α)⁻¹ j) (f _)`. -/
theorem apply_eq_coordAut (α : MulAut (Fin k → T)) (f : Fin k → T) (j : Fin k) :
    α f j = coordAut α ((coordPermHom α)⁻¹ j) (f ((coordPermHom α)⁻¹ j)) := by
  have h := apply_coordPermHom α f ((coordPermHom α)⁻¹ j)
  simpa using h

@[simp]
theorem coordAut_one (i : Fin k) : coordAut (1 : MulAut (Fin k → T)) i = 1 :=
  MulEquiv.ext fun t ↦ by
    have h := apply_coordPermHom (1 : MulAut (Fin k → T))
      (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) i
    simpa using h.symm

theorem coordAut_mul (α β : MulAut (Fin k → T)) (i : Fin k) :
    coordAut (α * β) i = coordAut α (coordPermHom β i) * coordAut β i :=
  MulEquiv.ext fun t ↦ by
    have h1 := apply_coordPermHom (α * β) (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) i
    have h2 := apply_coordPermHom α (β (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t))
      (coordPermHom β i)
    have h3 := apply_coordPermHom β (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) i
    simp only [MulAut.mul_apply, map_mul, Equiv.Perm.coe_mul, Function.comp_apply,
      MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] at h1 h2 h3
    rw [← h1, h2, h3]
    rfl

end CoordAction

end MulAut

namespace Subgroup

section ConjCoordAction

variable {G T : Type*} [Group G] [Group T] [hT : Group.IsNonabelianSimple T]
variable {M : Subgroup G} [hM : M.Normal] {k : ℕ}

/-- Conjugation homomorphism $G \to \mathrm{Aut}(\mathrm{Fin}(k) \to T)$ transported across
$e \colon M \simeq^* (\mathrm{Fin}(k) \to T)$. -/
def conjFinPiHom (e : M ≃* (Fin k → T)) : G →* MulAut (Fin k → T) where
  toFun g := (e.symm.trans (MulAut.conjNormal (H := M) g)).trans e
  map_one' := MulEquiv.ext fun f ↦ by simp
  map_mul' g₁ g₂ := MulEquiv.ext fun f ↦ by simp 

omit hT in
@[simp]
theorem conjFinPiHom_apply (e : M ≃* (Fin k → T)) (g : G) (b : M) :
    conjFinPiHom e g (e b) = e ⟨g * b.val * g⁻¹, hM.conj_mem b.val b.property g⟩ := by
  change e (MulAut.conjNormal (H := M) g (e.symm (e b))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- Conjugation-induced permutation homomorphism $G \to \mathrm{Sym}(k)$ on the coordinate
factors of a normal subgroup $M \simeq^* (\mathrm{Fin}(k) \to T)$. -/
noncomputable def coordPermHom (e : M ≃* (Fin k → T)) : G →* Equiv.Perm (Fin k) :=
  (MulAut.coordPermHom (T := T) (k := k)).comp (conjFinPiHom e)

/-- Coordinate conjugation automorphism induced by $g \in G$ on factor $i$ of
$M \simeq^* (\mathrm{Fin}(k) \to T)$. -/
noncomputable def coordConjAut (e : M ≃* (Fin k → T)) (g : G) (i : Fin k) : MulAut T :=
  MulAut.coordAut (conjFinPiHom e g) i

theorem coordPermHom_conj_apply (e : M ≃* (Fin k → T)) (g : G) (b : M) (i : Fin k) :
    e ⟨g * b.val * g⁻¹, hM.conj_mem b.val b.property g⟩ (coordPermHom e g i) =
      coordConjAut e g i (e b i) := by
  simpa only [conjFinPiHom_apply, coordPermHom, coordConjAut, MonoidHom.comp_apply] using
    MulAut.apply_coordPermHom (conjFinPiHom e g) (e b) i

theorem coordPermHom_conj_eq_one (e : M ≃* (Fin k → T)) (g : G) (b : M) (i : Fin k)
    (hb : ∀ j ≠ i, e b j = 1) (j : Fin k) (hj : j ≠ coordPermHom e g i) :
    e ⟨g * b.val * g⁻¹, hM.conj_mem b.val b.property g⟩ j = 1 := by
  have h := MulAut.apply_eq_coordAut (conjFinPiHom e g) (e b) j
  have hne : (coordPermHom e g)⁻¹ j ≠ i := fun heq ↦ hj (by simp [← heq])
  rw [← conjFinPiHom_apply e g b, h]
  change MulAut.coordAut (conjFinPiHom e g) _ (e b ((coordPermHom e g)⁻¹ j)) = 1
  rw [hb _ hne, map_one]

/-- Elements of $M$ act trivially on the coordinate factors of $M \simeq^* (\mathrm{Fin}(k) \to T)$.
-/
theorem coordPermHom_eq_one_of_mem (e : M ≃* (Fin k → T)) {g : G} (hg : g ∈ M) :
    coordPermHom e g = 1 := by
  refine Equiv.ext fun i ↦ Subgroup.coordFactor_injective_finPi (T := T) ?_
  have h := MulAut.map_coordFactor_coordPermHom (conjFinPiHom e g) i
  change (MonoidHom.mulSingle (fun _ : Fin k ↦ T)
      (MulAut.coordPermHom (conjFinPiHom e g) i)).range =
    (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i).range
  rw [← h]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    refine ⟨e ⟨g, hg⟩ i * t * (e ⟨g, hg⟩ i)⁻¹, funext fun j ↦ ?_⟩
    have hconj : conjFinPiHom e g (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) =
        e (⟨g, hg⟩ * e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t) * ⟨g, hg⟩⁻¹) := by
      have hc := conjFinPiHom_apply e g (e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t))
      rw [MulEquiv.apply_symm_apply] at hc
      exact hc
    simp only [MulEquiv.coe_toMonoidHom]
    rw [hconj, map_mul e, map_mul e, map_inv e, MulEquiv.apply_symm_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  · rintro _ ⟨t, rfl⟩
    refine ⟨MonoidHom.mulSingle _ i ((e ⟨g, hg⟩ i)⁻¹ * t * e ⟨g, hg⟩ i), ⟨_, rfl⟩,
      funext fun j ↦ ?_⟩
    have hconj : conjFinPiHom e g
        (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i ((e ⟨g, hg⟩ i)⁻¹ * t * e ⟨g, hg⟩ i)) =
        e (⟨g, hg⟩ * e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i
          ((e ⟨g, hg⟩ i)⁻¹ * t * e ⟨g, hg⟩ i)) * ⟨g, hg⟩⁻¹) := by
      have hc := conjFinPiHom_apply e g (e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i
        ((e ⟨g, hg⟩ i)⁻¹ * t * e ⟨g, hg⟩ i)))
      rw [MulEquiv.apply_symm_apply] at hc
      exact hc
    simp only [MulEquiv.coe_toMonoidHom]
    rw [hconj, map_mul e, map_mul e, map_inv e, MulEquiv.apply_symm_apply]
    by_cases hji : j = i
    · subst hji; simp [mul_assoc]
    · simp [hji]

/-- If $M$ is minimal normal in $G$, then `coordPermHom e` acts transitively on `Fin k`. -/
theorem isPretransitive_coordPermHom_range (e : M ≃* (Fin k → T))
    (hMmin : PaperLib.Subgroup.IsMinimalNormal M) :
    MulAction.IsPretransitive (coordPermHom e).range (Fin k) := by
  refine ⟨fun i j ↦ ?_⟩
  let S : Set (Fin k) := {l : Fin k | ∃ g : G, coordPermHom e g i = l}
  let K : Subgroup G :=
    (Subgroup.comap e.toMonoidHom
      { carrier := {f : Fin k → T | ∀ l : Fin k, l ∉ S → f l = 1}
        one_mem' := fun _ _ ↦ rfl
        mul_mem' := fun {f₁ f₂} h₁ h₂ l hl ↦ by simp [h₁ l hl, h₂ l hl]
        inv_mem' := fun {f} hf l hl ↦ by simp [hf l hl] }).map M.subtype
  have hKle : K ≤ M := fun _ hx ↦ by
    obtain ⟨b, _, rfl⟩ := hx; exact b.property
  have hKnorm : K.Normal := ⟨by
    rintro _ ⟨b, hb, rfl⟩ g
    refine ⟨⟨g * b.val * g⁻¹, hM.conj_mem b.val b.property g⟩, ?_, rfl⟩
    intro l hl
    have hpre : (coordPermHom e g)⁻¹ l ∉ S := fun ⟨g', hg'⟩ ↦ hl ⟨g * g', by
      rw [map_mul, Equiv.Perm.coe_mul, Function.comp_apply, hg']; simp⟩
    have h := MulAut.apply_eq_coordAut (conjFinPiHom e g) (e b) l
    change e ⟨g * b.val * g⁻¹, hM.conj_mem b.val b.property g⟩ l = 1
    rw [← conjFinPiHom_apply e g b, h]
    have hb' : e b ((coordPermHom e g)⁻¹ l) = 1 := hb _ hpre
    change MulAut.coordAut (conjFinPiHom e g) _ (e b ((coordPermHom e g)⁻¹ l)) = 1
    rw [hb', map_one]⟩
  have hKne : K ≠ ⊥ := fun hbot ↦ by
    have : Nontrivial T := hT.toIsSimpleGroup.toNontrivial
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    let b : M := e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) i t)
    have hbK : b.val ∈ K := ⟨b, fun l hl ↦ by
      have hli : l ≠ i := fun h ↦ hl ⟨1, by simp [h]⟩
      simp [b, hli], rfl⟩
    rw [hbot, Subgroup.mem_bot] at hbK
    have hbe : b = 1 := Subtype.ext hbK
    have h0 : t = 1 := by simpa [b] using congrFun (congrArg e hbe) i
    exact ht h0
  have hKM : K = M := (hMmin.eq_bot_or_eq_self hKnorm hKle).resolve_left hKne
  have : Nontrivial T := hT.toIsSimpleGroup.toNontrivial
  obtain ⟨t, ht⟩ := exists_ne (1 : T)
  let b : M := e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) j t)
  have hbK : b.val ∈ K := hKM.symm ▸ b.property
  obtain ⟨b', hb', hbb'⟩ := hbK
  have hbeq : b' = b := Subtype.ext hbb'
  subst hbeq
  by_contra hno
  have hjS : j ∉ S := fun ⟨g, hg⟩ ↦ hno ⟨⟨coordPermHom e g, ⟨g, rfl⟩⟩, hg⟩
  have h0 : t = 1 := by simpa [b] using hb' j hjS
  exact ht h0

end ConjCoordAction

/-! ### 3. Goursat's lemma, pairwise-surjective rigidity, and Scott's lemma -/

section ScottLemmaSection

/-- **Goursat's lemma for two nonabelian simple groups**: any subgroup $D \le T_1 \times T_2$
projecting surjectively onto both $T_1$ and $T_2$ is either $\top$ or the graph of an isomorphism
$T_1 \simeq^* T_2$. -/
theorem eq_top_or_exists_mulEquiv_of_subdirect_prod {T₁ T₂ : Type*} [Group T₁] [Group T₂]
    [Group.IsNonabelianSimple T₁] [Group.IsNonabelianSimple T₂]
    (D : Subgroup (T₁ × T₂))
    (h1 : Function.Surjective (fun d : D ↦ d.val.1))
    (h2 : Function.Surjective (fun d : D ↦ d.val.2)) :
    D = ⊤ ∨ ∃ α : T₁ ≃* T₂, ∀ p : T₁ × T₂, p ∈ D ↔ p.2 = α p.1 := by
  let K₂ : Subgroup T₂ :=
    { carrier := {y : T₂ | (1, y) ∈ D}
      one_mem' := D.one_mem
      mul_mem' := fun {a b} ha hb ↦ by simpa using D.mul_mem ha hb
      inv_mem' := fun {a} ha ↦ by simpa using D.inv_mem ha }
  have hK₂norm : K₂.Normal := ⟨fun y hy t ↦ by
    obtain ⟨⟨⟨x, t'⟩, hxt⟩, ht⟩ := h2 t
    dsimp only at ht; subst ht
    have hconj : (x, t') * (1, y) * (x, t')⁻¹ ∈ D :=
      D.mul_mem (D.mul_mem hxt hy) (D.inv_mem hxt)
    have heq : (x, t') * (1, y) * (x, t')⁻¹ = (1, t' * y * t'⁻¹) := Prod.ext (by simp) rfl
    change (1, t' * y * t'⁻¹) ∈ D
    exact heq ▸ hconj⟩
  rcases (inferInstance : IsSimpleGroup T₂).eq_bot_or_eq_top_of_normal K₂ with hbot | htop
  · right
    have huniq : ∀ x y₁ y₂, (x, y₁) ∈ D → (x, y₂) ∈ D → y₁ = y₂ := fun x y₁ y₂ h₁ h₂ ↦ by
      have hm : y₁ * y₂⁻¹ ∈ K₂ := by
        change (1, y₁ * y₂⁻¹) ∈ D
        simpa using D.mul_mem h₁ (D.inv_mem h₂)
      rw [hbot, Subgroup.mem_bot] at hm
      exact eq_of_mul_inv_eq_one hm
    have h1x : ∀ x : T₁, (x, (h1 x).choose.val.2) ∈ D := fun x ↦ by
      have hs := (h1 x).choose_spec
      dsimp only at hs
      exact (Prod.ext hs rfl : (h1 x).choose.val =
          (x, (h1 x).choose.val.2)) ▸ (h1 x).choose.property
    let f : T₁ →* T₂ :=
      { toFun := fun x ↦ (h1 x).choose.val.2
        map_one' := huniq 1 _ 1 (h1x 1) D.one_mem
        map_mul' := fun x₁ x₂ ↦ huniq (x₁ * x₂) _ _ (h1x (x₁ * x₂))
          (by simpa using D.mul_mem (h1x x₁) (h1x x₂)) }
    have hf_mem : ∀ x : T₁, (x, f x) ∈ D := h1x
    have hfsurj : Function.Surjective f := fun y ↦ by
      obtain ⟨⟨⟨x, y'⟩, hxy⟩, hy⟩ := h2 y
      dsimp only at hy; subst hy
      exact ⟨x, huniq x (f x) y' (hf_mem x) hxy⟩
    have hfinj : Function.Injective f := by
      rw [← MonoidHom.ker_eq_bot_iff]
      rcases (inferInstance : IsSimpleGroup T₁).eq_bot_or_eq_top_of_normal f.ker with hkb | hkt
      · exact hkb
      · exfalso
        have : Nontrivial T₂ := (inferInstance : IsSimpleGroup T₂).toNontrivial
        obtain ⟨y, hy⟩ := exists_ne (1 : T₂)
        obtain ⟨x, rfl⟩ := hfsurj y
        have hxm : x ∈ f.ker := hkt.symm ▸ Subgroup.mem_top x
        exact hy hxm
    let α : T₁ ≃* T₂ := MulEquiv.ofBijective f ⟨hfinj, hfsurj⟩
    refine ⟨α, fun ⟨x, y⟩ ↦ ⟨fun hxy ↦ huniq x y (f x) hxy (hf_mem x), fun hy ↦ ?_⟩⟩
    dsimp only at hy
    rw [hy]; exact hf_mem x
  · left
    refine top_unique fun ⟨x, y⟩ _ ↦ ?_
    obtain ⟨⟨⟨x', y'⟩, hxy'⟩, hx⟩ := h1 x
    dsimp only at hx; subst hx
    have hky : (1, y'⁻¹ * y) ∈ D := by
      have hm : y'⁻¹ * y ∈ K₂ := htop.symm ▸ Subgroup.mem_top _
      exact hm
    simpa [mul_assoc] using D.mul_mem hxy' hky

private lemma finPi_generated_by_mulSingle {T : Type*} [Group T] {m : ℕ}
    {S : Subgroup (Fin m → T)}
    (hS : ∀ (i : Fin m) (t : T), MonoidHom.mulSingle (fun _ : Fin m ↦ T) i t ∈ S) :
    S = ⊤ := by
  induction m with
  | zero => exact top_unique fun f _ ↦ (Subsingleton.elim f 1).symm ▸ S.one_mem
  | succ m ih =>
    refine top_unique fun f _ ↦ ?_
    let f' : Fin m → T := fun i ↦ f i.castSucc
    let emb : (Fin m → T) →* (Fin (m + 1) → T) :=
      { toFun := fun g ↦ Fin.snoc g 1
        map_one' := funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j
        map_mul' := fun g₁ g₂ ↦ funext fun j ↦ Fin.lastCases (by simp) (fun i ↦ by simp) j }
    have hS' : S.comap emb = ⊤ := ih fun i t ↦ by
      have heq : emb (MonoidHom.mulSingle (fun _ : Fin m ↦ T) i t) =
          MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i.castSucc t := funext fun j ↦
        Fin.lastCases (by simp [emb, (Fin.castSucc_ne_last i).symm]) (fun l ↦ by
          by_cases hli : l = i
          · subst hli; simp [emb]
          · simp [emb, hli]) j
      change emb (MonoidHom.mulSingle (fun _ : Fin m ↦ T) i t) ∈ S
      rw [heq]; exact hS i.castSucc t
    have hf'_mem : emb f' ∈ S := by
      have hm : f' ∈ S.comap emb := hS'.symm ▸ Subgroup.mem_top _
      exact hm
    have hlast : MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) (Fin.last m) (f (Fin.last m)) ∈ S :=
      hS (Fin.last m) (f (Fin.last m))
    have hmul : emb f' * MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) (Fin.last m)
        (f (Fin.last m)) = f := funext fun j ↦
      Fin.lastCases (by simp [emb]) (fun i ↦ by simp [emb, f', Fin.castSucc_ne_last]) j
    exact hmul ▸ S.mul_mem hf'_mem hlast

/-- **Pairwise-surjective rigidity (Hall–Ribet)**: a subgroup of `Fin m → T` ($T$ nonabelian
simple) with surjective projections onto every coordinate and every pair of distinct coordinates
equals $\top$. -/
theorem eq_top_of_surjective_pair_finPi {T : Type*} [Group T] [hT : Group.IsNonabelianSimple T] :
    ∀ {m : ℕ} (S : Subgroup (Fin m → T)),
      (∀ i : Fin m, Function.Surjective (fun s : S ↦ s.val i)) →
      (∀ i j : Fin m, i ≠ j → Function.Surjective (fun s : S ↦ (s.val i, s.val j))) →
      S = ⊤
  | 0, S, _, _ => top_unique fun f _ ↦ (Subsingleton.elim f 1).symm ▸ S.one_mem
  | 1, S, h1, _ => top_unique fun f _ ↦ by
      obtain ⟨⟨s, hs⟩, h0⟩ := h1 0 (f 0)
      have hsf : s = f := funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h0
      exact hsf ▸ hs
  | m + 2, S, h1, h2 => by
      let π : (Fin (m + 2) → T) →* (Fin (m + 1) → T) :=
        { toFun := fun f i ↦ f i.castSucc
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl }
      have hπS : S.map π = ⊤ := eq_top_of_surjective_pair_finPi (S.map π)
        (fun i t ↦ by
          obtain ⟨⟨s, hs⟩, hst⟩ := h1 i.castSucc t
          exact ⟨⟨π s, ⟨s, hs, rfl⟩⟩, hst⟩)
        (fun i j hij p ↦ by
          obtain ⟨⟨s, hs⟩, hst⟩ := h2 i.castSucc j.castSucc
            (fun h ↦ hij (Fin.castSucc_injective _ h)) p
          exact ⟨⟨π s, ⟨s, hs, rfl⟩⟩, hst⟩)
      let last : Fin (m + 2) := Fin.last (m + 1)
      let K : Subgroup T := S.comap (MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last)
      have hKnorm : K.Normal := ⟨fun t ht u ↦ by
        obtain ⟨⟨s, hs⟩, hsu⟩ := h1 last u
        dsimp only at hsu
        have hconj : s * MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last t * s⁻¹ ∈ S :=
          S.mul_mem (S.mul_mem hs ht) (S.inv_mem hs)
        have heq : s * MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last t * s⁻¹ =
            MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last (u * t * u⁻¹) := funext fun j ↦
          Fin.lastCases (by simp [last, hsu]) (fun i ↦ by simp [last, Fin.castSucc_ne_last]) j
        change MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last (u * t * u⁻¹) ∈ S
        exact heq ▸ hconj⟩
      rcases hT.toIsSimpleGroup.eq_bot_or_eq_top_of_normal K with hKbot | hKtop
      · exfalso
        have hπ_inj : Function.Injective (π.comp S.subtype) := by
          rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
          intro ⟨s, hs⟩ hker
          have hcast : ∀ i : Fin (m + 1), s i.castSucc = 1 := fun i ↦ congrFun hker i
          have hsing : s = MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last (s last) :=
            funext fun j ↦ Fin.lastCases (by simp [last])
              (fun i ↦ by simp [last, Fin.castSucc_ne_last, hcast i]) j
          have hmem : s last ∈ K := by
            change MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last (s last) ∈ S
            exact hsing ▸ hs
          rw [hKbot, Subgroup.mem_bot] at hmem
          exact Subgroup.mem_bot.mpr (Subtype.ext (by change s = 1; rw [hsing, hmem, map_one]))
        have hπ_surj : Function.Surjective (π.comp S.subtype) := fun f ↦ by
          have hf : f ∈ S.map π := hπS.symm ▸ Subgroup.mem_top f
          obtain ⟨s, hs, hsf⟩ := hf
          exact ⟨⟨s, hs⟩, hsf⟩
        let eπ : (Fin (m + 1) → T) ≃* S := (MulEquiv.ofBijective (π.comp S.subtype)
          ⟨hπ_inj, hπ_surj⟩).symm
        let ψ : (Fin (m + 1) → T) →* T :=
          (Pi.evalMonoidHom (fun _ : Fin (m + 2) ↦ T) last).comp (S.subtype.comp eπ.toMonoidHom)
        have hψ_surj : Function.Surjective ψ := fun t ↦ by
          obtain ⟨s, hst⟩ := h1 last t
          exact ⟨eπ.symm s, by simpa [ψ] using hst⟩
        have hcomp_dich : ∀ i : Fin (m + 1),
            (ψ.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i)).range = ⊥ ∨
            (ψ.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i)).range = ⊤ := fun i ↦ by
          let L : Subgroup (Fin (m + 1) → T) :=
            (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i).range
          have hLnorm : L.Normal := coordFactor_normal i
          have hRnorm : (L.map ψ).Normal := ⟨fun y hy t ↦ by
            obtain ⟨x, hx, rfl⟩ := hy
            obtain ⟨g, rfl⟩ := hψ_surj t
            exact ⟨g * x * g⁻¹, hLnorm.conj_mem x hx g, by simp [map_mul, map_inv]⟩⟩
          have hEq : L.map ψ =
              (ψ.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i)).range := by
            ext t; simp [L]
          rw [← hEq]
          exact hT.toIsSimpleGroup.eq_bot_or_eq_top_of_normal (L.map ψ)
        have hex : ∃ i₀ : Fin (m + 1),
            (ψ.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i₀)).range = ⊤ := by
          by_contra hall
          push Not at hall
          have hker : ψ.ker = ⊤ := finPi_generated_by_mulSingle fun i t ↦ by
            have hbot : (ψ.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i)).range = ⊥ :=
              (hcomp_dich i).resolve_right (hall i)
            have hm : ψ (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i t) ∈
                (ψ.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i)).range := ⟨t, rfl⟩
            rwa [hbot, Subgroup.mem_bot] at hm
          have : Nontrivial T := hT.toIsSimpleGroup.toNontrivial
          obtain ⟨t, ht⟩ := exists_ne (1 : T)
          obtain ⟨f, rfl⟩ := hψ_surj t
          have hfm : f ∈ ψ.ker := hker.symm ▸ Subgroup.mem_top f
          exact ht hfm
        obtain ⟨i₀, hi₀⟩ := hex
        have hdep : ∀ f : Fin (m + 1) → T, f i₀ = 1 → ψ f = 1 := fun f hf0 ↦ by
          have hcomm : ∀ u : T, ψ f * u = u * ψ f := fun u ↦ by
            have hu : u ∈ (ψ.comp (MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i₀)).range :=
              hi₀.symm ▸ Subgroup.mem_top u
            obtain ⟨x, rfl⟩ := hu
            have hfx : f * MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i₀ x =
                MonoidHom.mulSingle (fun _ : Fin (m + 1) ↦ T) i₀ x * f := funext fun j ↦ by
              by_cases hji : j = i₀
              · subst hji; simp [hf0]
              · simp [hji]
            simpa only [MonoidHom.comp_apply, ← map_mul] using congrArg ψ hfx
          have hZ : ψ f ∈ Subgroup.center T :=
            Subgroup.mem_center_iff.mpr fun u ↦ (hcomm u).symm
          rwa [hT.center_eq_bot, Subgroup.mem_bot] at hZ
        have : Nontrivial T := hT.toIsSimpleGroup.toNontrivial
        obtain ⟨t, ht⟩ := exists_ne (1 : T)
        obtain ⟨s, hs⟩ := h2 i₀.castSucc last (Fin.castSucc_ne_last i₀) (1, t)
        have hsi₀ : (π s.val) i₀ = 1 := congrArg Prod.fst hs
        have hslast : s.val last = t := congrArg Prod.snd hs
        have hψeq : ψ (π s.val) = s.val last := by
          have he : eπ (π s.val) = s := eπ.apply_symm_apply s
          change (eπ (π s.val)).val last = s.val last
          rw [he]
        exact ht (hslast ▸ hψeq ▸ hdep (π s.val) hsi₀)
      · refine top_unique fun f _ ↦ ?_
        have hf : π f ∈ S.map π := hπS.symm ▸ Subgroup.mem_top _
        obtain ⟨s, hs, hsf⟩ := hf
        have hdiff : s⁻¹ * f = MonoidHom.mulSingle (fun _ : Fin (m + 2) ↦ T) last
            ((s last)⁻¹ * f last) := funext fun j ↦
          Fin.lastCases (by simp [last])
            (fun i ↦ by
              have hi : s i.castSucc = f i.castSucc := congrFun hsf i
              simp [last, Fin.castSucc_ne_last, hi]) j
        have hkm : (s last)⁻¹ * f last ∈ K := hKtop.symm ▸ Subgroup.mem_top _
        have hdiff_mem : s⁻¹ * f ∈ S := hdiff.symm ▸ hkm
        simpa [mul_assoc] using S.mul_mem hs hdiff_mem

/-- **Scott's lemma**: every subdirect product $D \le (\mathrm{Fin}(k) \to T)$ of a nonabelian
simple group $T$ is the exact direct product of full diagonals on the classes of the canonical
equivalence relation $r(i, j) \iff \neg\mathrm{Surjective}(D \to T_i \times T_j)$. -/
theorem exists_setoid_diagonal_of_surjective_eval {T : Type*} [Group T]
    [hT : Group.IsNonabelianSimple T] {k : ℕ} (D : Subgroup (Fin k → T))
    (hsurj : ∀ i : Fin k, Function.Surjective (fun d : D ↦ d.val i)) :
    ∃ (r : Setoid (Fin k)) (α : Fin k → MulAut T),
      (∀ i j : Fin k, r.r i j ↔ ¬ Function.Surjective (fun d : D ↦ (d.val i, d.val j))) ∧
      ∀ f : Fin k → T, f ∈ D ↔
        ∀ i j : Fin k, r.r i j → (α i).symm (f i) = (α j).symm (f j) := by
  classical
  let rel : Fin k → Fin k → Prop := fun i j ↦ ¬ Function.Surjective (fun d : D ↦ (d.val i, d.val j))
  have hrel_iff : ∀ i j : Fin k,
      rel i j ↔ ∃ β : MulAut T, ∀ d : D, d.val j = β (d.val i) := fun i j ↦ by
    let p : (Fin k → T) →* T × T :=
      MonoidHom.prod (Pi.evalMonoidHom (fun _ : Fin k ↦ T) i)
        (Pi.evalMonoidHom (fun _ : Fin k ↦ T) j)
    have hsurj_iff : Function.Surjective (fun d : D ↦ (d.val i, d.val j)) ↔ D.map p = ⊤ := by
      constructor
      · intro h; refine top_unique fun q _ ↦ ?_
        obtain ⟨⟨d, hd⟩, hq⟩ := h q
        exact ⟨d, hd, hq⟩
      · intro htop q
        have hq : q ∈ D.map p := htop.symm ▸ Subgroup.mem_top q
        obtain ⟨d, hd, hdq⟩ := hq
        exact ⟨⟨d, hd⟩, hdq⟩
    have h1 : Function.Surjective (fun x : D.map p ↦ x.val.1) := fun t ↦ by
      obtain ⟨⟨d, hd⟩, hdt⟩ := hsurj i t
      exact ⟨⟨p d, ⟨d, hd, rfl⟩⟩, hdt⟩
    have h2 : Function.Surjective (fun x : D.map p ↦ x.val.2) := fun t ↦ by
      obtain ⟨⟨d, hd⟩, hdt⟩ := hsurj j t
      exact ⟨⟨p d, ⟨d, hd, rfl⟩⟩, hdt⟩
    constructor
    · intro hns
      rcases eq_top_or_exists_mulEquiv_of_subdirect_prod (D.map p) h1 h2 with htop | ⟨β, hβ⟩
      · exact (hns (hsurj_iff.mpr htop)).elim
      · exact ⟨β, fun d ↦ (hβ (p d)).mp ⟨d.val, d.property, rfl⟩⟩
    · rintro ⟨β, hβ⟩ hsur
      have : Nontrivial T := hT.toIsSimpleGroup.toNontrivial
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      obtain ⟨d, hd⟩ := hsur (1, t)
      have h1' : d.val i = 1 := congrArg Prod.fst hd
      have h2' : d.val j = t := congrArg Prod.snd hd
      have hβd := hβ d
      rw [h1', h2', map_one] at hβd
      exact ht hβd
  let r : Setoid (Fin k) :=
    { r := rel
      iseqv :=
        { refl := fun i ↦ (hrel_iff i i).mpr ⟨1, fun _ ↦ rfl⟩
          symm := fun {i j} hij ↦ by
            obtain ⟨β, hβ⟩ := (hrel_iff i j).mp hij
            exact (hrel_iff j i).mpr ⟨β.symm, fun d ↦ by rw [hβ d, MulEquiv.symm_apply_apply]⟩
          trans := fun {i j l} hij hjl ↦ by
            obtain ⟨β₁, hβ₁⟩ := (hrel_iff i j).mp hij
            obtain ⟨β₂, hβ₂⟩ := (hrel_iff j l).mp hjl
            exact (hrel_iff i l).mpr ⟨β₁.trans β₂, fun d ↦ by
              rw [hβ₂ d, hβ₁ d]; rfl⟩ } }
  let cls (i : Fin k) : Finset (Fin k) := Finset.univ.filter (fun j ↦ r.r i j)
  have hcls_ne : ∀ i : Fin k, (cls i).Nonempty := fun i ↦
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, r.iseqv.refl i⟩⟩
  let rep (i : Fin k) : Fin k := (cls i).min' (hcls_ne i)
  have hrep_r : ∀ i : Fin k, r.r (rep i) i := fun i ↦
    r.iseqv.symm (Finset.mem_filter.mp (Finset.min'_mem (cls i) (hcls_ne i))).2
  have hrep_eq : ∀ {i j : Fin k}, r.r i j → rep i = rep j := fun {i j} hij ↦ by
    have hcls_eq : cls i = cls j := by
      ext l
      simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hil ↦ r.iseqv.trans (r.iseqv.symm hij) hil, fun hjl ↦ r.iseqv.trans hij hjl⟩
    simp only [rep, hcls_eq]
  let α : Fin k → MulAut T := fun i ↦ ((hrel_iff (rep i) i).mp (hrep_r i)).choose
  have hα_spec : ∀ (i : Fin k) (d : D), d.val i = α i (d.val (rep i)) := fun i ↦
    ((hrel_iff (rep i) i).mp (hrep_r i)).choose_spec
  refine ⟨r, α, fun _ _ ↦ Iff.rfl, fun f ↦ ⟨fun hf i j hij ↦ ?_, fun hf ↦ ?_⟩⟩
  · have h1 := hα_spec i ⟨f, hf⟩
    have h2 := hα_spec j ⟨f, hf⟩
    dsimp only at h1 h2
    rw [h1, h2, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hrep_eq hij]
  · let q := Quotient r
    let m : ℕ := Fintype.card q
    let eQ : Fin m ≃ q := (Fintype.equivFin q).symm
    let embed : (Fin m → T) →* (Fin k → T) :=
      { toFun := fun g i ↦ α i (g (eQ.symm (Quotient.mk r i)))
        map_one' := funext fun i ↦ by simp
        map_mul' := fun g₁ g₂ ↦ funext fun i ↦ by simp [map_mul] }
    let S : Subgroup (Fin m → T) := D.comap embed
    have hD_mem : ∀ d : D,
        (fun a : Fin m ↦ (α (eQ a).out).symm (d.val (eQ a).out)) ∈ S := fun d ↦ by
      change embed (fun a : Fin m ↦ (α (eQ a).out).symm (d.val (eQ a).out)) ∈ D
      have heq : embed (fun a : Fin m ↦ (α (eQ a).out).symm (d.val (eQ a).out)) = d.val :=
        funext fun i ↦ by
          have hout : r.r (eQ (eQ.symm (Quotient.mk r i))).out i := by
            rw [Equiv.apply_symm_apply]
            exact Quotient.exact (Quotient.out_eq (Quotient.mk r i))
          have h1 := hα_spec (eQ (eQ.symm (Quotient.mk r i))).out d
          have h2 := hα_spec i d
          change α i ((α (eQ (eQ.symm (Quotient.mk r i))).out).symm
            (d.val (eQ (eQ.symm (Quotient.mk r i))).out)) = d.val i
          rw [h1, MulEquiv.symm_apply_apply, hrep_eq hout, ← h2]
      exact heq.symm ▸ d.property
    have hS_top : S = ⊤ := eq_top_of_surjective_pair_finPi S
      (fun a t ↦ by
        obtain ⟨d, hd⟩ := hsurj (eQ a).out (α (eQ a).out t)
        refine ⟨⟨fun b ↦ (α (eQ b).out).symm (d.val (eQ b).out), hD_mem d⟩, ?_⟩
        simp [hd])
      (fun a b hab ⟨t₁, t₂⟩ ↦ by
        have hnr : ¬ r.r (eQ a).out (eQ b).out := fun hr ↦ hab <| eQ.injective <| by
          rw [← Quotient.out_eq (eQ a), ← Quotient.out_eq (eQ b)]
          exact Quotient.sound hr
        have hsur : Function.Surjective (fun d : D ↦ (d.val (eQ a).out, d.val (eQ b).out)) :=
          not_not.mp hnr
        obtain ⟨d, hd⟩ := hsur (α (eQ a).out t₁, α (eQ b).out t₂)
        have hd1 : d.val (eQ a).out = α (eQ a).out t₁ := congrArg Prod.fst hd
        have hd2 : d.val (eQ b).out = α (eQ b).out t₂ := congrArg Prod.snd hd
        refine ⟨⟨fun c ↦ (α (eQ c).out).symm (d.val (eQ c).out), hD_mem d⟩, ?_⟩
        ext <;> simp [hd1, hd2])
    let g : Fin m → T := fun a ↦ (α (eQ a).out).symm (f (eQ a).out)
    have hgf : embed g = f := funext fun i ↦ by
      have hout : r.r (eQ (eQ.symm (Quotient.mk r i))).out i := by
        rw [Equiv.apply_symm_apply]
        exact Quotient.exact (Quotient.out_eq (Quotient.mk r i))
      change α i ((α (eQ (eQ.symm (Quotient.mk r i))).out).symm
        (f (eQ (eQ.symm (Quotient.mk r i))).out)) = f i
      rw [hf _ _ hout, MulEquiv.apply_symm_apply]
    have hgS : g ∈ S := hS_top.symm ▸ Subgroup.mem_top g
    exact hgf ▸ hgS

/-- Every full diagonal subgroup `{(α i t) | t : T}` of `Fin k → T` ($k \ge 1$, $T$ nonabelian
simple) is self-normalizing in `Fin k → T`. -/
theorem normalizer_fullDiagonal_eq_self {T : Type*} [Group T] [hT : Group.IsNonabelianSimple T]
    {k : ℕ} (hk : 1 ≤ k) (α : Fin k → MulAut T)
    (D : Subgroup (Fin k → T))
    (hD : ∀ f : Fin k → T, f ∈ D ↔ ∃ t : T, ∀ i : Fin k, f i = α i t) :
    Subgroup.normalizer (D : Set (Fin k → T)) = D := by
  refine le_antisymm (fun g hg ↦ ?_) Subgroup.le_normalizer
  let i₀ : Fin k := ⟨0, by omega⟩
  let u : T := (α i₀).symm (g i₀)
  refine (hD g).mpr ⟨u, fun i ↦ ?_⟩
  have hcomm : ∀ t : T, (u⁻¹ * (α i).symm (g i)) * t = t * (u⁻¹ * (α i).symm (g i)) := fun t ↦ by
    let f : Fin k → T := fun j ↦ α j t
    have hfD : f ∈ D := (hD f).mpr ⟨t, fun _ ↦ rfl⟩
    have hconj : g * f * g⁻¹ ∈ D := (Subgroup.mem_normalizer_iff.mp hg f).mp hfD
    obtain ⟨t', ht'⟩ := (hD (g * f * g⁻¹)).mp hconj
    have hi₀ : g i₀ * α i₀ t * (g i₀)⁻¹ = α i₀ t' := ht' i₀
    have hi : g i * α i t * (g i)⁻¹ = α i t' := ht' i
    have h1 : u * t * u⁻¹ = t' := by
      have := congrArg (α i₀).symm hi₀
      simpa [u, map_mul, map_inv] using this
    have h2 : (α i).symm (g i) * t * ((α i).symm (g i))⁻¹ = t' := by
      have := congrArg (α i).symm hi
      simpa [map_mul, map_inv] using this
    have h3 : u * t * u⁻¹ = (α i).symm (g i) * t * ((α i).symm (g i))⁻¹ := h1.trans h2.symm
    have h4 : u⁻¹ * (α i).symm (g i) * t = t * (u⁻¹ * (α i).symm (g i)) := by
      have := congrArg (fun x ↦ u⁻¹ * x * (α i).symm (g i)) h3
      simpa [mul_assoc] using this.symm
    exact h4
  have hZ : u⁻¹ * (α i).symm (g i) ∈ Subgroup.center T :=
    Subgroup.mem_center_iff.mpr fun t ↦ (hcomm t).symm
  rw [hT.center_eq_bot, Subgroup.mem_bot] at hZ
  have hu : (α i).symm (g i) = u := by
    have := congrArg (u * ·) hZ
    simpa [mul_assoc] using this
  rw [← hu, MulEquiv.apply_symm_apply]

end ScottLemmaSection

end Subgroup
