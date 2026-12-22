module

public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import Mathlib.Algebra.DirectSum.Module

import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-!
# Additivity of Goldie Uniform Dimension

This module proves the additivity of Goldie uniform dimension (`Module.uniformDim`) and finite
Goldie dimension (`Module.HasFiniteGoldieDim`) under finite products, finite dependent products,
and finite direct sums over arbitrary rings (T. Y. Lam, *Lectures on Modules and Rings*,
Corollary 6.10):

1. **Essential submodules and direct products**:
   - `TauCeti.IsEssential.hasIndependentSubmodulesOfCard`: an essential submodule $E \le M$ has the
     same independent submodule cardinalities as $M$.
   - `TauCeti.IsEssential.sup_inl_inr`: if $E_1 \le M$ and $E_2 \le N$ are essential submodules,
     then $E_1 \oplus E_2 \le M \times N$ is essential.
2. **Binary product additivity (`Module.uniformDim_prod`)**:
   - $\mathrm{udim}_R(M \times N) = \mathrm{udim}_R(M) + \mathrm{udim}_R(N)$ in
     $\mathbb{N}_\infty$ for arbitrary left modules $M, N$ over a ring $R$.
3. **Characterization of finite Goldie dimension (`Module.HasFiniteGoldieDim.prod_iff`)**:
   - `Module.hasFiniteGoldieDim_iff_uniformDim_lt_top`: a left $R$-module $M$ has finite Goldie
     dimension if and only if $\mathrm{udim}_R(M) < \top$.
   - `Module.HasFiniteGoldieDim.prod_iff`: $M \times N$ has finite Goldie dimension if and only if
     both $M$ and $N$ have finite Goldie dimension.
4. **Finite products and finite direct sums (`Module.uniformDim_pi`, `Module.uniformDim_finsupp`)**:
   - For any finite index type $\iota$,
     $\mathrm{udim}_R(\prod_{i \in \iota} M_i) = \sum_{i \in \iota} \mathrm{udim}_R(M_i)$ and
     $\mathrm{udim}_R(\bigoplus_{i \in \iota} M_i) = \sum_{i \in \iota} \mathrm{udim}_R(M_i)$.

## Main declarations

* `TauCeti.IsEssential.hasIndependentSubmodulesOfCard`, `TauCeti.IsEssential.sup_inl_inr`
* `Module.HasIndependentSubmodulesOfCard.prod_add`
* `Module.uniformDim_prod`
* `Module.hasFiniteGoldieDim_iff_uniformDim_lt_top`, `Module.HasFiniteGoldieDim.prod_iff`
* `Module.uniformDim_pi`, `Module.uniformDim_finsupp`
* `Module.uniformDim_int_prod`, `Module.uniformDim_fin_fun_int`

## References

* Laura Cossu, *Some applications of a new approach to factorization*, arXiv:2312.08145 (2023)
  (source licensed under CC BY 4.0).
-/

public section

section ModularLatticeHelpers

private lemma disjoint_sup_right_of_disjoint_sup_left {α : Type*} [Lattice α] [BoundedOrder α]
    [IsModularLattice α] {a b c : α} (hab : Disjoint a b) (habc : Disjoint (a ⊔ b) c) :
    Disjoint a (c ⊔ b) := by
  rw [disjoint_iff] at hab habc ⊢
  have hmod : (c ⊔ b) ⊓ (a ⊔ b) = b := by
    rw [sup_comm c b, sup_inf_assoc_of_le c (le_sup_right : b ≤ a ⊔ b),
      inf_comm c (a ⊔ b), habc, sup_bot_eq]
  calc
    a ⊓ (c ⊔ b) = (a ⊓ (a ⊔ b)) ⊓ (c ⊔ b) := by
      rw [inf_of_le_left (le_sup_left : a ≤ a ⊔ b)]
    _ = a ⊓ ((c ⊔ b) ⊓ (a ⊔ b)) := by rw [inf_assoc, inf_comm (a ⊔ b) (c ⊔ b)]
    _ = a ⊓ b := by rw [hmod]
    _ = ⊥ := hab

private lemma iSupIndep_of_le {ι : Sort*} {α : Type*} [CompleteLattice α] {u v : ι → α}
    (hv : iSupIndep v) (huv : ∀ i, u i ≤ v i) : iSupIndep u := by
  intro i
  exact (hv i).mono (huv i) (iSup₂_mono fun j _ ↦ huv j)

private lemma iSupIndep_reindex {ι ι' : Sort*} {α : Type*} [CompleteLattice α] (e : ι ≃ ι')
    {u : ι' → α} (hu : iSupIndep u) : iSupIndep (u ∘ e) := by
  intro i
  refine (hu (e i)).mono_right ?_
  refine iSup₂_le fun j hj ↦ ?_
  exact le_iSup₂ (f := fun k (_ : k ≠ e i) ↦ u k) (e j) (e.injective.ne hj)

private lemma iSupIndep_of_map_injective {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f)
    {ι : Sort*} {u : ι → Submodule R M} (hu : iSupIndep fun i ↦ (u i).map f) :
    iSupIndep u := by
  intro i
  rw [disjoint_iff]
  apply Submodule.map_injective_of_injective hf
  rw [Submodule.map_inf _ hf, Submodule.map_iSup]
  have hsup : (⨆ j, (⨆ (_ : j ≠ i), u j).map f) = ⨆ (j) (_ : j ≠ i), (u j).map f := by
    refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
    · by_cases hji : j = i
      · subst hji
        simp
      · have h1 : (⨆ (_ : j ≠ i), u j) = u j := iSup_pos hji
        rw [h1]
        exact le_iSup₂ (f := fun k (_ : k ≠ i) ↦ (u k).map f) j hji
    · have h1 : u j ≤ ⨆ (_ : j ≠ i), u j := le_iSup (fun _ : j ≠ i ↦ u j) hj
      exact (Submodule.map_mono h1).trans
        (le_iSup (fun k ↦ (⨆ (_ : k ≠ i), u k).map f) j)
  rw [hsup, Submodule.map_bot]
  exact disjoint_iff.mp (hu i)

private lemma map_ne_bot_of_injective {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] (f : M →ₗ[R] N) (hf : Function.Injective f)
    {K : Submodule R M} (hK : K ≠ ⊥) : K.map f ≠ ⊥ := by
  intro hc
  apply hK
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ (⊥ : Submodule R N) := hc ▸ Submodule.mem_map_of_mem hx
  exact (Submodule.mem_bot R).mpr (hf (by rw [(Submodule.mem_bot R).mp hfx, map_zero]))

end ModularLatticeHelpers

section EssentialAndProductSemiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- If $E \le M$ is an essential submodule (`TauCeti.IsEssential`) and $M$ admits an independent
family of $n$ nonzero submodules, then $E$ also admits an independent family of $n$ nonzero
submodules. -/
theorem TauCeti.IsEssential.hasIndependentSubmodulesOfCard {E : Submodule R M}
    (hE : TauCeti.IsEssential E) {n : ℕ}
    (hM : Module.HasIndependentSubmodulesOfCard R M n) :
    Module.HasIndependentSubmodulesOfCard R E n := by
  rcases hM with ⟨W, hne, hind⟩
  refine ⟨fun i ↦ (W i).comap E.subtype, fun i hbot ↦ ?_, ?_⟩
  · dsimp only at hbot
    have hmap : ((W i).comap E.subtype).map E.subtype = E ⊓ W i :=
      Submodule.map_comap_subtype E (W i)
    rw [hbot, Submodule.map_bot] at hmap
    exact hne i (TauCeti.isEssential_iff.mp hE (W i) hmap.symm)
  · refine iSupIndep_of_map_injective E.subtype E.injective_subtype ?_
    have hmap : (fun i ↦ ((W i).comap E.subtype).map E.subtype) = fun i ↦ E ⊓ W i := by
      ext i
      rw [Submodule.map_comap_subtype]
    rw [hmap]
    exact iSupIndep_of_le hind fun _ ↦ inf_le_right

private lemma isEssential_uniformDim_eq {E : Submodule R M} (hE : TauCeti.IsEssential E) :
    Module.uniformDim R E = Module.uniformDim R M :=
  le_antisymm E.uniformDim_le
    ((Module.uniformDim_le_iff _).mpr fun _ hn ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard
        (hE.hasIndependentSubmodulesOfCard hn))

/-- If $E_1 \le M$ and $E_2 \le N$ are essential submodules, then
$E_1 \oplus E_2 = \mathrm{inl}(E_1) \sqcup \mathrm{inr}(E_2)$ is an essential submodule of
$M \times N$. -/
theorem TauCeti.IsEssential.sup_inl_inr {E₁ : Submodule R M} {E₂ : Submodule R N}
    (hE₁ : TauCeti.IsEssential E₁) (hE₂ : TauCeti.IsEssential E₂) :
    TauCeti.IsEssential
      (E₁.map (LinearMap.inl R M N) ⊔ E₂.map (LinearMap.inr R M N)) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  rintro ⟨x, y⟩ hxy
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := fun h ↦ hxy (Prod.ext rfl h)
    obtain ⟨r, hry, hry0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hE₂ y hy
    refine ⟨r, Submodule.mem_sup_right ⟨r • y, hry, by ext <;> simp⟩, ?_⟩
    intro hzero
    exact hry0 (congrArg Prod.snd hzero)
  · obtain ⟨r, hrx, hrx0⟩ := TauCeti.isEssential_iff_forall_exists_smul.mp hE₁ x hx
    by_cases hry : r • y = 0
    · refine ⟨r, Submodule.mem_sup_left ⟨r • x, hrx, ?_⟩, ?_⟩
      · ext <;> simp [hry]
      · intro hzero
        exact hrx0 (congrArg Prod.fst hzero)
    · obtain ⟨s, hsry, hsry0⟩ :=
        TauCeti.isEssential_iff_forall_exists_smul.mp hE₂ (r • y) hry
      refine ⟨s * r, ?_, ?_⟩
      · have h1 : (s • (r • x), (0 : N)) ∈
            (E₁.map (LinearMap.inl R M N) ⊔ E₂.map (LinearMap.inr R M N)) :=
          Submodule.mem_sup_left ⟨s • (r • x), E₁.smul_mem s hrx, rfl⟩
        have h2 : ((0 : M), s • (r • y)) ∈
            (E₁.map (LinearMap.inl R M N) ⊔ E₂.map (LinearMap.inr R M N)) :=
          Submodule.mem_sup_right ⟨s • (r • y), hsry, rfl⟩
        have hsum := Submodule.add_mem _ h1 h2
        simpa [mul_smul] using hsum
      · intro hzero
        have hsnd : (s * r) • y = 0 := congrArg Prod.snd hzero
        rw [mul_smul] at hsnd
        exact hsry0 hsnd

private lemma iSupIndep_finAddCases_prod {m n : ℕ} {U : Fin m → Submodule R M}
    {V : Fin n → Submodule R N} (hU : iSupIndep U) (hV : iSupIndep V) :
    iSupIndep (Fin.addCases (motive := fun _ ↦ Submodule R (M × N))
      (fun i ↦ (U i).map (LinearMap.inl R M N))
      (fun j ↦ (V j).map (LinearMap.inr R M N))) := by
  let W : Fin (m + n) → Submodule R (M × N) :=
    Fin.addCases (motive := fun _ ↦ Submodule R (M × N))
      (fun i ↦ (U i).map (LinearMap.inl R M N))
      (fun j ↦ (V j).map (LinearMap.inr R M N))
  intro k
  refine Fin.addCases
    (motive := fun k ↦ Disjoint (W k) (⨆ (l : Fin (m + n)) (_ : l ≠ k), W l))
    (fun i ↦ ?_) (fun j ↦ ?_) k
  · dsimp only [W]
    rw [Fin.addCases_left, disjoint_iff, eq_bot_iff]
    rintro ⟨x, y⟩ ⟨hxU, hxrest⟩
    rcases hxU with ⟨u, huU, hxy⟩
    have hx0 : u = x := (Prod.mk.inj hxy).1
    have hy0 : (0 : N) = y := (Prod.mk.inj hxy).2
    have hfst_le :
        (⨆ (l : Fin (m + n)) (_ : l ≠ Fin.castAdd n i), W l).map (LinearMap.fst R M N) ≤
          ⨆ (i' : Fin m) (_ : i' ≠ i), U i' := by
      rw [Submodule.map_iSup]
      refine iSup_le fun l ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hl ↦ ?_
      refine Fin.addCases
        (motive := fun l ↦ l ≠ Fin.castAdd n i →
          (W l).map (LinearMap.fst R M N) ≤ ⨆ (i' : Fin m) (_ : i' ≠ i), U i')
        (fun i' hi' ↦ ?_) (fun j' _ ↦ ?_) l hl
      · have hne : i' ≠ i := fun h ↦ hi' (congrArg (Fin.castAdd n) h)
        dsimp only [W]
        rw [Fin.addCases_left]
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact le_iSup₂ (f := fun r (_ : r ≠ i) ↦ U r) i' hne hu
      · dsimp only [W]
        rw [Fin.addCases_right]
        rintro _ ⟨_, ⟨v, -, rfl⟩, rfl⟩
        exact Submodule.zero_mem _
    have hfst_mem : LinearMap.fst R M N (x, y) ∈ ⨆ (i' : Fin m) (_ : i' ≠ i), U i' :=
      hfst_le (Submodule.mem_map_of_mem hxrest)
    rw [← hx0] at hfst_mem
    have hu_bot : u ∈ (⊥ : Submodule R M) :=
      (disjoint_iff.mp (hU i)) ▸ ⟨huU, hfst_mem⟩
    have hu0 : u = 0 := (Submodule.mem_bot R).mp hu_bot
    simp [← hx0, ← hy0, hu0]
  · dsimp only [W]
    rw [Fin.addCases_right, disjoint_iff, eq_bot_iff]
    rintro ⟨x, y⟩ ⟨hyV, hyrest⟩
    rcases hyV with ⟨v, hvV, hxy⟩
    have hx0 : (0 : M) = x := (Prod.mk.inj hxy).1
    have hy0 : v = y := (Prod.mk.inj hxy).2
    have hsnd_le :
        (⨆ (l : Fin (m + n)) (_ : l ≠ Fin.natAdd m j), W l).map (LinearMap.snd R M N) ≤
          ⨆ (j' : Fin n) (_ : j' ≠ j), V j' := by
      rw [Submodule.map_iSup]
      refine iSup_le fun l ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hl ↦ ?_
      refine Fin.addCases
        (motive := fun l ↦ l ≠ Fin.natAdd m j →
          (W l).map (LinearMap.snd R M N) ≤ ⨆ (j' : Fin n) (_ : j' ≠ j), V j')
        (fun i' _ ↦ ?_) (fun j' hj' ↦ ?_) l hl
      · dsimp only [W]
        rw [Fin.addCases_left]
        rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
        exact Submodule.zero_mem _
      · have hne : j' ≠ j := fun h ↦ hj' (congrArg (Fin.natAdd m) h)
        dsimp only [W]
        rw [Fin.addCases_right]
        rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact le_iSup₂ (f := fun r (_ : r ≠ j) ↦ V r) j' hne hv
    have hsnd_mem : LinearMap.snd R M N (x, y) ∈ ⨆ (j' : Fin n) (_ : j' ≠ j), V j' :=
      hsnd_le (Submodule.mem_map_of_mem hyrest)
    rw [← hy0] at hsnd_mem
    have hv_bot : v ∈ (⊥ : Submodule R N) :=
      (disjoint_iff.mp (hV j)) ▸ ⟨hvV, hsnd_mem⟩
    have hv0 : v = 0 := (Submodule.mem_bot R).mp hv_bot
    simp [← hx0, ← hy0, hv0]

/-- If $M$ admits an independent family of $m$ nonzero submodules and $N$ admits an independent
family of $n$ nonzero submodules, then $M \times N$ admits an independent family of $m + n$
nonzero submodules. -/
theorem Module.HasIndependentSubmodulesOfCard.prod_add {m n : ℕ}
    (hM : Module.HasIndependentSubmodulesOfCard R M m)
    (hN : Module.HasIndependentSubmodulesOfCard R N n) :
    Module.HasIndependentSubmodulesOfCard R (M × N) (m + n) := by
  rcases hM with ⟨U, hUne, hUind⟩
  rcases hN with ⟨V, hVne, hVind⟩
  let W : Fin (m + n) → Submodule R (M × N) :=
    Fin.addCases (motive := fun _ ↦ Submodule R (M × N))
      (fun i ↦ (U i).map (LinearMap.inl R M N))
      (fun j ↦ (V j).map (LinearMap.inr R M N))
  refine ⟨W, fun k ↦ ?_, iSupIndep_finAddCases_prod hUind hVind⟩
  refine Fin.addCases (motive := fun k ↦ W k ≠ ⊥)
    (fun i ↦ by
      dsimp only [W]
      rw [Fin.addCases_left]
      exact map_ne_bot_of_injective (LinearMap.inl R M N) LinearMap.inl_injective (hUne i))
    (fun j ↦ by
      dsimp only [W]
      rw [Fin.addCases_right]
      exact map_ne_bot_of_injective (LinearMap.inr R M N) LinearMap.inr_injective (hVne j))
    k

private lemma hasIndependentSubmodulesOfCard_toNat_of_uniformDim_ne_top
    (hfin : Module.uniformDim R M ≠ ⊤) :
    Module.HasIndependentSubmodulesOfCard R M (Module.uniformDim R M).toNat := by
  rcases ENat.ne_top_iff_exists.mp hfin with ⟨m, hm⟩
  rw [← hm, ENat.toNat_natCast]
  rcases m with _ | m
  · exact Module.HasIndependentSubmodulesOfCard.zero R M
  · by_contra hnot
    have hle : Module.uniformDim R M ≤ (m : ℕ∞) := by
      rw [Module.uniformDim_le_iff]
      intro n hn
      by_contra! hgt
      have hsucc : m + 1 ≤ n := by exact_mod_cast Order.add_one_le_of_lt hgt
      exact hnot (hn.anti hsucc)
    rw [← hm] at hle
    norm_cast at hle
    omega

private lemma uniformDim_add_le_uniformDim_prod :
    Module.uniformDim R M + Module.uniformDim R N ≤ Module.uniformDim R (M × N) := by
  by_cases htop : Module.uniformDim R (M × N) = ⊤
  · rw [htop]
    exact le_top
  · have hM_ne_top : Module.uniformDim R M ≠ ⊤ := by
      intro hMtop
      have hle : Module.uniformDim R M ≤ Module.uniformDim R (M × N) :=
        Module.uniformDim_le_of_injective LinearMap.inl_injective
      rw [hMtop] at hle
      exact htop (top_le_iff.mp hle)
    have hN_ne_top : Module.uniformDim R N ≠ ⊤ := by
      intro hNtop
      have hle : Module.uniformDim R N ≤ Module.uniformDim R (M × N) :=
        Module.uniformDim_le_of_injective LinearMap.inr_injective
      rw [hNtop] at hle
      exact htop (top_le_iff.mp hle)
    have hM := hasIndependentSubmodulesOfCard_toNat_of_uniformDim_ne_top hM_ne_top
    have hN := hasIndependentSubmodulesOfCard_toNat_of_uniformDim_ne_top hN_ne_top
    have hMN := hM.prod_add hN
    have hle := Module.le_uniformDim_of_hasIndependentSubmodulesOfCard hMN
    rw [Nat.cast_add, ENat.natCast_toNat hM_ne_top, ENat.natCast_toNat hN_ne_top] at hle
    exact hle

end EssentialAndProductSemiring

section DirectSumUpperBoundAndAdditivity

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

private lemma card_le_of_le_iSup_isUniform :
    ∀ (d k : ℕ) (U : Fin d → Submodule R M),
      iSupIndep U →
      (∀ i, Module.IsUniform R (U i)) →
      ∀ (W : Fin k → Submodule R M),
        (∀ j, W j ≤ ⨆ i, U i) →
        (∀ j, W j ≠ ⊥) →
        iSupIndep W →
        k ≤ d
  | 0, 0, _, _, _, _, _, _, _ => le_rfl
  | 0, k + 1, U, _, _, W, hWle, hWne, _ => by
    exfalso
    have hbot : (⨆ i : Fin 0, U i) = ⊥ := by simp
    have h0 := hWle 0
    rw [hbot, le_bot_iff] at h0
    exact hWne 0 h0
  | d + 1, 0, _, _, _, _, _, _, _ => Nat.zero_le (d + 1)
  | d + 1, k + 1, U, hUind, hUunif, W, hWle, hWne, hWind => by
    let E' : Submodule R M := ⨆ i : Fin d, U (Fin.castSucc i)
    let L : Submodule R M := U (Fin.last d)
    have hEL_eq : (⨆ i : Fin (d + 1), U i) = E' ⊔ L := by
      refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le ?_ ?_)
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · exact le_sup_right
        · exact le_sup_of_le_left (le_iSup (fun r : Fin d ↦ U (Fin.castSucc r)) i')
      · exact iSup_le fun i' ↦ le_iSup U (Fin.castSucc i')
      · exact le_iSup U (Fin.last d)
    have hEL_disj : Disjoint E' L := by
      refine (iSupIndep_def.mp hUind (Fin.last d)).symm.mono_left ?_
      refine iSup_le fun i' ↦ ?_
      exact le_iSup₂ (f := fun r (_ : r ≠ Fin.last d) ↦ U r)
        (Fin.castSucc i') (Fin.castSucc_ne_last i')
    by_cases hall : ∀ j : Fin (k + 1), W j ⊓ E' ≠ ⊥
    · have hle_d : k + 1 ≤ d :=
        card_le_of_le_iSup_isUniform d (k + 1) (fun i ↦ U (Fin.castSucc i))
          (hUind.comp (Fin.castSucc_injective d))
          (fun i ↦ hUunif (Fin.castSucc i))
          (fun j ↦ W j ⊓ E')
          (fun _ ↦ inf_le_right)
          hall
          (iSupIndep_of_le hWind fun _ ↦ inf_le_left)
      exact Nat.le_succ_of_le hle_d
    · push Not at hall
      rcases hall with ⟨j₀, hj₀⟩
      let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap 0 j₀
      let W' : Fin (k + 1) → Submodule R M := W ∘ σ
      have hW'0 : W' 0 ⊓ E' = ⊥ := by
        simpa [W', σ] using hj₀
      have hW'le : ∀ j, W' j ≤ E' ⊔ L := fun j ↦ hEL_eq ▸ hWle (σ j)
      have hW'ne : ∀ j, W' j ≠ ⊥ := fun j ↦ hWne (σ j)
      have hW'ind : iSupIndep W' := iSupIndep_reindex σ hWind
      let Wtil : Fin k → Submodule R M := fun j ↦ (W' 0 ⊔ W' j.succ) ⊓ E'
      have hWtil_ne : ∀ j : Fin k, Wtil j ≠ ⊥ := by
        intro j
        obtain ⟨x₀, hx₀W, hx₀_ne⟩ := (Submodule.ne_bot_iff (W' 0)).mp (hW'ne 0)
        obtain ⟨x₁, hx₁W, hx₁_ne⟩ := (Submodule.ne_bot_iff (W' j.succ)).mp (hW'ne j.succ)
        obtain ⟨e₀, he₀, l₀, hl₀, hsum₀⟩ := Submodule.mem_sup.mp (hW'le 0 hx₀W)
        obtain ⟨e₁, he₁, l₁, hl₁, hsum₁⟩ := Submodule.mem_sup.mp (hW'le j.succ hx₁W)
        have hl₀_ne : l₀ ≠ 0 := by
          intro hl₀0
          have hx₀E' : x₀ ∈ E' := by
            rw [← hsum₀, hl₀0, add_zero]
            exact he₀
          have hx₀_bot : x₀ ∈ (⊥ : Submodule R M) := hW'0 ▸ ⟨hx₀W, hx₀E'⟩
          exact hx₀_ne ((Submodule.mem_bot R).mp hx₀_bot)
        by_cases hl₁_ne : l₁ = 0
        · have hx₁E' : x₁ ∈ E' := by
            rw [← hsum₁, hl₁_ne, add_zero]
            exact he₁
          intro hbot
          have hx₁_bot : x₁ ∈ (⊥ : Submodule R M) :=
            hbot ▸ ⟨Submodule.mem_sup_right hx₁W, hx₁E'⟩
          exact hx₁_ne ((Submodule.mem_bot R).mp hx₁_bot)
        · have hunifL := (Module.isUniform_iff_inf_ne_bot.mp (hUunif (Fin.last d))).2
          let P₀ : Submodule R L := Submodule.span R {⟨l₀, hl₀⟩}
          let P₁ : Submodule R L := Submodule.span R {⟨l₁, hl₁⟩}
          have hP₀_ne : P₀ ≠ ⊥ := by
            rw [Submodule.ne_bot_iff]
            refine ⟨⟨l₀, hl₀⟩, Submodule.subset_span (Set.mem_singleton _), ?_⟩
            exact Subtype.coe_ne_coe.mp hl₀_ne
          have hP₁_ne : P₁ ≠ ⊥ := by
            rw [Submodule.ne_bot_iff]
            refine ⟨⟨l₁, hl₁⟩, Submodule.subset_span (Set.mem_singleton _), ?_⟩
            exact Subtype.coe_ne_coe.mp hl₁_ne
          obtain ⟨y, hy_inf, hy_ne⟩ := (Submodule.ne_bot_iff (P₀ ⊓ P₁)).mp (hunifL hP₀_ne hP₁_ne)
          obtain ⟨hy₀, hy₁⟩ := hy_inf
          obtain ⟨r₀, hr₀⟩ := Submodule.mem_span_singleton.mp hy₀
          obtain ⟨r₁, hr₁⟩ := Submodule.mem_span_singleton.mp hy₁
          have hrl : r₀ • l₀ = r₁ • l₁ :=
            (congrArg Subtype.val hr₀).trans (congrArg Subtype.val hr₁).symm
          have hrl_ne : r₀ • l₀ ≠ 0 := by
            intro hzero
            apply hy_ne
            ext
            exact (congrArg Subtype.val hr₀).symm.trans hzero
          let z : M := r₀ • x₀ - r₁ • x₁
          have hz_sup : z ∈ W' 0 ⊔ W' j.succ :=
            Submodule.sub_mem _
              (Submodule.mem_sup_left (Submodule.smul_mem _ r₀ hx₀W))
              (Submodule.mem_sup_right (Submodule.smul_mem _ r₁ hx₁W))
          have hz_eq : z = r₀ • e₀ - r₁ • e₁ := by
            calc
              z = r₀ • (e₀ + l₀) - r₁ • (e₁ + l₁) := by simp [z, hsum₀, hsum₁]
              _ = (r₀ • e₀ - r₁ • e₁) + (r₀ • l₀ - r₁ • l₁) := by
                simp only [smul_add]
                abel
              _ = r₀ • e₀ - r₁ • e₁ := by rw [hrl, sub_self, add_zero]
          have hz_E' : z ∈ E' := by
            rw [hz_eq]
            exact E'.sub_mem (E'.smul_mem r₀ he₀) (E'.smul_mem r₁ he₁)
          have hz_ne : z ≠ 0 := by
            intro hz0
            have heq : r₀ • x₀ = r₁ • x₁ := sub_eq_zero.mp hz0
            have hrx₀_W1 : r₀ • x₀ ∈ W' j.succ := by
              rw [heq]
              exact (W' j.succ).smul_mem r₁ hx₁W
            have hdisj01 : Disjoint (W' 0) (W' j.succ) :=
              (iSupIndep_def.mp hW'ind 0).mono_right
                (le_iSup₂ (f := fun r (_ : r ≠ 0) ↦ W' r) j.succ (Fin.succ_ne_zero j))
            have hrx₀_zero : r₀ • x₀ = 0 :=
              (Submodule.mem_bot R).mp
                ((disjoint_iff.mp hdisj01) ▸ ⟨(W' 0).smul_mem r₀ hx₀W, hrx₀_W1⟩)
            have hrl_in_E' : r₀ • l₀ ∈ E' := by
              have hsub : r₀ • (e₀ + l₀) - r₀ • e₀ = r₀ • l₀ := by
                rw [smul_add, add_sub_cancel_left]
              rw [← hsub, hsum₀, hrx₀_zero, zero_sub]
              exact E'.neg_mem (E'.smul_mem r₀ he₀)
            have hrl_bot : r₀ • l₀ ∈ (⊥ : Submodule R M) :=
              (disjoint_iff.mp hEL_disj) ▸ ⟨hrl_in_E', L.smul_mem r₀ hl₀⟩
            exact hrl_ne ((Submodule.mem_bot R).mp hrl_bot)
          intro hbot
          exact hz_ne ((Submodule.mem_bot R).mp (hbot ▸ ⟨hz_sup, hz_E'⟩))
      have hWtil_ind : iSupIndep Wtil := by
        rw [iSupIndep_def]
        intro j
        rw [disjoint_iff, eq_bot_iff]
        intro z ⟨hz_j, hz_rest⟩
        let B : Submodule R M := ⨆ (j' : Fin k) (_ : j' ≠ j), W' j'.succ
        have hrest_le : (⨆ (j' : Fin k) (_ : j' ≠ j), Wtil j') ≤ (W' 0 ⊔ B) ⊓ E' := by
          refine iSup₂_le fun j' hj' ↦ le_inf ?_ inf_le_right
          refine inf_le_of_left_le (sup_le le_sup_left ?_)
          exact le_sup_of_le_right
            (le_iSup₂ (f := fun r (_ : r ≠ j) ↦ W' r.succ) j' hj')
        have hz_mem : z ∈ ((W' 0 ⊔ W' j.succ) ⊓ (W' 0 ⊔ B)) ⊓ E' :=
          ⟨⟨hz_j.1, (hrest_le hz_rest).1⟩, hz_j.2⟩
        have hmod : (W' 0 ⊔ W' j.succ) ⊓ (W' 0 ⊔ B) =
            W' j.succ ⊓ (W' 0 ⊔ B) ⊔ W' 0 := by
          rw [sup_comm _ (W' 0)]
          exact sup_inf_assoc_of_le (W' j.succ) (le_sup_left : W' 0 ≤ W' 0 ⊔ B)
        have hdisj_succ : W' j.succ ⊓ (W' 0 ⊔ B) = ⊥ := by
          rw [← disjoint_iff]
          refine (iSupIndep_def.mp hW'ind j.succ).mono_right (sup_le ?_ ?_)
          · exact le_iSup₂ (f := fun r (_ : r ≠ j.succ) ↦ W' r) 0 (Fin.succ_ne_zero j).symm
          · refine iSup₂_le fun j' hj' ↦ ?_
            have hne : j'.succ ≠ j.succ := fun h ↦ hj' (Fin.succ_injective _ h)
            exact le_iSup₂ (f := fun r (_ : r ≠ j.succ) ↦ W' r) j'.succ hne
        rw [hmod, hdisj_succ, bot_sup_eq, hW'0] at hz_mem
        exact hz_mem
      have hle_d : k ≤ d :=
        card_le_of_le_iSup_isUniform d k (fun i ↦ U (Fin.castSucc i))
          (hUind.comp (Fin.castSucc_injective d))
          (fun i ↦ hUunif (Fin.castSucc i))
          Wtil
          (fun _ ↦ inf_le_right)
          hWtil_ne
          hWtil_ind
      exact Nat.succ_le_succ hle_d

private lemma isUniform_of_not_hasIndependentSubmodulesOfCard_succ {m : ℕ}
    {U : Fin m → Submodule R M} (hne : ∀ i, U i ≠ ⊥) (hind : iSupIndep U)
    (hmax : ¬ Module.HasIndependentSubmodulesOfCard R M (m + 1)) (i₀ : Fin m) :
    Module.IsUniform R (U i₀) := by
  rw [Module.isUniform_iff_not_disjoint]
  refine ⟨?_, fun I J hI hJ hdisj ↦ ?_⟩
  · obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff (U i₀)).mp (hne i₀)
    exact ⟨⟨⟨x, hxU⟩, 0, Subtype.coe_ne_coe.mp hx0⟩⟩
  · apply hmax
    let I' : Submodule R M := I.map (U i₀).subtype
    let J' : Submodule R M := J.map (U i₀).subtype
    have hI'ne : I' ≠ ⊥ := map_ne_bot_of_injective (U i₀).subtype (U i₀).injective_subtype hI
    have hJ'ne : J' ≠ ⊥ := map_ne_bot_of_injective (U i₀).subtype (U i₀).injective_subtype hJ
    have hI'le : I' ≤ U i₀ := Submodule.map_subtype_le (U i₀) I
    have hJ'le : J' ≤ U i₀ := Submodule.map_subtype_le (U i₀) J
    have hI'J'_disj : Disjoint I' J' := by
      rw [disjoint_iff]
      have hmap := Submodule.map_inf (U i₀).subtype (U i₀).injective_subtype (p := I) (q := J)
      rw [disjoint_iff.mp hdisj, Submodule.map_bot] at hmap
      exact hmap.symm
    let U' : Fin (m + 1) → Submodule R M :=
      Fin.cases (motive := fun _ ↦ Submodule R M) I' (Function.update U i₀ J')
    refine ⟨U', ?_, ?_⟩
    · intro k
      refine Fin.cases (motive := fun k ↦ U' k ≠ ⊥) hI'ne (fun i ↦ ?_) k
      by_cases hi : i = i₀
      · rw [hi]
        simp only [U', Fin.cases_succ, Function.update_self]
        exact hJ'ne
      · simp only [U', Fin.cases_succ, Function.update_of_ne hi]
        exact hne i
    · intro k
      refine Fin.cases
        (motive := fun k ↦ Disjoint (U' k) (⨆ (l : Fin (m + 1)) (_ : l ≠ k), U' l))
        ?_ (fun i ↦ ?_) k
      · change Disjoint I' (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l)
        have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l) ≤
            J' ⊔ (⨆ (i : Fin m) (_ : i ≠ i₀), U i) := by
          refine iSup₂_le fun l hl ↦ ?_
          refine Fin.cases
            (motive := fun l ↦ l ≠ 0 → U' l ≤ J' ⊔ (⨆ (i : Fin m) (_ : i ≠ i₀), U i))
            (fun h0 ↦ (h0 rfl).elim) (fun i _ ↦ ?_) l hl
          by_cases hi : i = i₀
          · rw [hi]
            simp only [U', Fin.cases_succ, Function.update_self]
            exact le_sup_left
          · simp only [U', Fin.cases_succ, Function.update_of_ne hi]
            exact le_sup_of_le_right (le_iSup₂ (f := fun r (_ : r ≠ i₀) ↦ U r) i hi)
        refine Disjoint.mono_right hsup ?_
        rw [sup_comm]
        exact disjoint_sup_right_of_disjoint_sup_left hI'J'_disj
          ((hind i₀).mono_left (sup_le hI'le hJ'le))
      · change Disjoint (Function.update U i₀ J' i)
          (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l)
        by_cases hi : i = i₀
        · rw [hi]
          simp only [Function.update_self]
          have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ i₀.succ), U' l) ≤
              I' ⊔ (⨆ (r : Fin m) (_ : r ≠ i₀), U r) := by
            refine iSup₂_le fun l hl ↦ ?_
            refine Fin.cases
              (motive := fun l ↦ l ≠ i₀.succ → U' l ≤ I' ⊔ (⨆ (r : Fin m) (_ : r ≠ i₀), U r))
              (fun _ ↦ le_sup_left) (fun r hr ↦ ?_) l hl
            have hne_r : r ≠ i₀ := fun h ↦ hr (congrArg Fin.succ h)
            simp only [U', Fin.cases_succ, Function.update_of_ne hne_r]
            exact le_sup_of_le_right (le_iSup₂ (f := fun s (_ : s ≠ i₀) ↦ U s) r hne_r)
          refine Disjoint.mono_right hsup ?_
          rw [sup_comm]
          exact disjoint_sup_right_of_disjoint_sup_left hI'J'_disj.symm
            ((hind i₀).mono_left (sup_le hJ'le hI'le))
        · simp only [Function.update_of_ne hi]
          have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l) ≤
              ⨆ (r : Fin m) (_ : r ≠ i), U r := by
            refine iSup₂_le fun l hl ↦ ?_
            refine Fin.cases
              (motive := fun l ↦ l ≠ i.succ → U' l ≤ ⨆ (r : Fin m) (_ : r ≠ i), U r)
              (fun _ ↦ ?_) (fun r hr ↦ ?_) l hl
            · exact hI'le.trans (le_iSup₂ (f := fun s (_ : s ≠ i) ↦ U s) i₀ (Ne.symm hi))
            · have hne_r : r ≠ i := fun h ↦ hr (congrArg Fin.succ h)
              by_cases hr₀ : r = i₀
              · rw [hr₀]
                simp only [U', Fin.cases_succ, Function.update_self]
                exact hJ'le.trans (le_iSup₂ (f := fun s (_ : s ≠ i) ↦ U s) i₀ (hr₀ ▸ hne_r))
              · simp only [U', Fin.cases_succ, Function.update_of_ne hr₀]
                exact le_iSup₂ (f := fun s (_ : s ≠ i) ↦ U s) r hne_r
          exact (hind i).mono_right hsup

private lemma isEssential_iSup_of_not_hasIndependentSubmodulesOfCard_succ {m : ℕ}
    {U : Fin m → Submodule R M} (hne : ∀ i, U i ≠ ⊥) (hind : iSupIndep U)
    (hmax : ¬ Module.HasIndependentSubmodulesOfCard R M (m + 1)) :
    TauCeti.IsEssential (⨆ i, U i) := by
  rw [TauCeti.isEssential_iff]
  intro K hinf
  by_contra hK
  apply hmax
  let U' : Fin (m + 1) → Submodule R M := Fin.cases (motive := fun _ ↦ Submodule R M) K U
  refine ⟨U', ?_, ?_⟩
  · intro j
    refine Fin.cases (motive := fun j ↦ U' j ≠ ⊥) hK (fun i ↦ hne i) j
  · intro j
    refine Fin.cases
      (motive := fun j ↦ Disjoint (U' j) (⨆ (l : Fin (m + 1)) (_ : l ≠ j), U' l))
      ?_ (fun i ↦ ?_) j
    · change Disjoint K (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l)
      have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ 0), U' l) ≤ ⨆ i, U i := by
        refine iSup₂_le fun l hl ↦ ?_
        refine Fin.cases
          (motive := fun l ↦ l ≠ 0 → U' l ≤ ⨆ i, U i)
          (fun h0 ↦ (h0 rfl).elim) (fun i _ ↦ le_iSup U i) l hl
      exact (disjoint_iff.mpr hinf).symm.mono_right hsup
    · change Disjoint (U i) (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l)
      have hsup : (⨆ (l : Fin (m + 1)) (_ : l ≠ i.succ), U' l) ≤
          K ⊔ (⨆ (i' : Fin m) (_ : i' ≠ i), U i') := by
        refine iSup₂_le fun l hl ↦ ?_
        refine Fin.cases
          (motive := fun l ↦ l ≠ i.succ → U' l ≤ K ⊔ (⨆ (i' : Fin m) (_ : i' ≠ i), U i'))
          (fun _ ↦ le_sup_left) (fun i' hi' ↦ ?_) l hl
        have hne_i : i' ≠ i := fun h ↦ hi' (congrArg Fin.succ h)
        exact le_sup_of_le_right
          (le_iSup₂ (f := fun r (_ : r ≠ i) ↦ U r) i' hne_i)
      refine Disjoint.mono_right hsup ?_
      refine disjoint_sup_right_of_disjoint_sup_left (hind i) ?_
      refine (disjoint_iff.mpr hinf).mono_left (sup_le (le_iSup U i) ?_)
      exact iSup₂_le fun i' _ ↦ le_iSup U i'

private lemma not_hasIndependentSubmodulesOfCard_toNat_succ_of_ne_top
    (hfin : Module.uniformDim R M ≠ ⊤) :
    ¬ Module.HasIndependentSubmodulesOfCard R M ((Module.uniformDim R M).toNat + 1) := by
  intro hsucc
  have hle := Module.le_uniformDim_of_hasIndependentSubmodulesOfCard hsucc
  rw [Nat.cast_add, Nat.cast_one, ENat.natCast_toNat hfin] at hle
  rcases ENat.ne_top_iff_exists.mp hfin with ⟨m, hm⟩
  rw [← hm] at hle
  norm_cast at hle
  omega

variable (R M N) in
/-- **Additivity of Goldie uniform dimension over binary products** (T. Y. Lam, *Lectures on
Modules and Rings*, Corollary 6.10): for any left modules $M, N$ over a ring $R$,
$\mathrm{udim}_R(M \times N) = \mathrm{udim}_R(M) + \mathrm{udim}_R(N)$ in $\mathbb{N}_\infty$. -/
theorem Module.uniformDim_prod :
    Module.uniformDim R (M × N) = Module.uniformDim R M + Module.uniformDim R N := by
  apply le_antisymm
  · by_cases hMtop : Module.uniformDim R M = ⊤
    · simp [hMtop]
    by_cases hNtop : Module.uniformDim R N = ⊤
    · simp [hNtop]
    let m : ℕ := (Module.uniformDim R M).toNat
    let n : ℕ := (Module.uniformDim R N).toNat
    have hm_eq : (m : ℕ∞) = Module.uniformDim R M := ENat.natCast_toNat hMtop
    have hn_eq : (n : ℕ∞) = Module.uniformDim R N := ENat.natCast_toNat hNtop
    have hm_max : ¬ Module.HasIndependentSubmodulesOfCard R M (m + 1) :=
      not_hasIndependentSubmodulesOfCard_toNat_succ_of_ne_top hMtop
    have hn_max : ¬ Module.HasIndependentSubmodulesOfCard R N (n + 1) :=
      not_hasIndependentSubmodulesOfCard_toNat_succ_of_ne_top hNtop
    rcases hasIndependentSubmodulesOfCard_toNat_of_uniformDim_ne_top hMtop with ⟨U, hUne, hUind⟩
    rcases hasIndependentSubmodulesOfCard_toNat_of_uniformDim_ne_top hNtop with ⟨V, hVne, hVind⟩
    have hE₁ : TauCeti.IsEssential (⨆ i, U i) :=
      isEssential_iSup_of_not_hasIndependentSubmodulesOfCard_succ hUne hUind hm_max
    have hE₂ : TauCeti.IsEssential (⨆ j, V j) :=
      isEssential_iSup_of_not_hasIndependentSubmodulesOfCard_succ hVne hVind hn_max
    let W₀ : Fin (m + n) → Submodule R (M × N) :=
      Fin.addCases (motive := fun _ ↦ Submodule R (M × N))
        (fun i ↦ (U i).map (LinearMap.inl R M N))
        (fun j ↦ (V j).map (LinearMap.inr R M N))
    have hW₀_ind : iSupIndep W₀ := iSupIndep_finAddCases_prod hUind hVind
    have hW₀_unif : ∀ k : Fin (m + n), Module.IsUniform R (W₀ k) := by
      intro k
      refine Fin.addCases (motive := fun k ↦ Module.IsUniform R (W₀ k))
        (fun i ↦ ?_) (fun j ↦ ?_) k
      · have hunif_i : Module.IsUniform R (U i) :=
          isUniform_of_not_hasIndependentSubmodulesOfCard_succ hUne hUind hm_max i
        let e : U i ≃ₗ[R] W₀ (Fin.castAdd n i) :=
          (LinearEquiv.ofInjective
            ((LinearMap.inl R M N).comp (U i).subtype)
            (LinearMap.inl_injective.comp (U i).injective_subtype)).trans
            (LinearEquiv.ofEq _ (W₀ (Fin.castAdd n i))
              (by
                dsimp only [W₀]
                rw [Fin.addCases_left, LinearMap.range_comp, Submodule.range_subtype]))
        rw [← Module.uniformDim_eq_one_iff] at hunif_i ⊢
        rw [← e.uniformDim_eq]
        exact hunif_i
      · have hunif_j : Module.IsUniform R (V j) :=
          isUniform_of_not_hasIndependentSubmodulesOfCard_succ hVne hVind hn_max j
        let e : V j ≃ₗ[R] W₀ (Fin.natAdd m j) :=
          (LinearEquiv.ofInjective
            ((LinearMap.inr R M N).comp (V j).subtype)
            (LinearMap.inr_injective.comp (V j).injective_subtype)).trans
            (LinearEquiv.ofEq _ (W₀ (Fin.natAdd m j))
              (by
                dsimp only [W₀]
                rw [Fin.addCases_right, LinearMap.range_comp, Submodule.range_subtype]))
        rw [← Module.uniformDim_eq_one_iff] at hunif_j ⊢
        rw [← e.uniformDim_eq]
        exact hunif_j
    let E : Submodule R (M × N) :=
      (⨆ i, U i).map (LinearMap.inl R M N) ⊔ (⨆ j, V j).map (LinearMap.inr R M N)
    have hE_ess : TauCeti.IsEssential E := hE₁.sup_inl_inr hE₂
    have hE_eq : E = ⨆ k, W₀ k := by
      change ((⨆ i, U i).map (LinearMap.inl R M N) ⊔ (⨆ j, V j).map (LinearMap.inr R M N)) =
        ⨆ k, W₀ k
      rw [Submodule.map_iSup, Submodule.map_iSup]
      refine le_antisymm (sup_le (iSup_le fun i ↦ ?_) (iSup_le fun j ↦ ?_)) (iSup_le fun k ↦ ?_)
      · have hleft : (U i).map (LinearMap.inl R M N) = W₀ (Fin.castAdd n i) := by
          simp only [W₀, Fin.addCases_left]
        rw [hleft]
        exact le_iSup W₀ (Fin.castAdd n i)
      · have hright : (V j).map (LinearMap.inr R M N) = W₀ (Fin.natAdd m j) := by
          simp only [W₀, Fin.addCases_right]
        rw [hright]
        exact le_iSup W₀ (Fin.natAdd m j)
      · refine Fin.addCases
          (motive := fun k ↦ W₀ k ≤
            (⨆ i, (U i).map (LinearMap.inl R M N)) ⊔ (⨆ j, (V j).map (LinearMap.inr R M N)))
          (fun i ↦ by
            simp only [W₀, Fin.addCases_left]
            exact le_sup_of_le_left (le_iSup (fun r ↦ (U r).map (LinearMap.inl R M N)) i))
          (fun j ↦ by
            simp only [W₀, Fin.addCases_right]
            exact le_sup_of_le_right (le_iSup (fun s ↦ (V s).map (LinearMap.inr R M N)) j))
          k
    rw [← hm_eq, ← hn_eq, ← Nat.cast_add, Module.uniformDim_le_iff]
    intro k hk
    rcases hE_ess.hasIndependentSubmodulesOfCard hk with ⟨W, hWne, hWind⟩
    have hle_mn : k ≤ m + n :=
      card_le_of_le_iSup_isUniform (m + n) k W₀ hW₀_ind hW₀_unif
        (fun j ↦ (W j).map E.subtype)
        (fun j ↦ hE_eq ▸ Submodule.map_subtype_le E (W j))
        (fun j ↦ map_ne_bot_of_injective E.subtype E.injective_subtype (hWne j))
        (LinearMap.iSupIndep_map E.subtype E.injective_subtype hWind)
    exact Nat.cast_le.mpr hle_mn
  · exact uniformDim_add_le_uniformDim_prod

private lemma hasIndependentSubmodulesOfCard_fin_iSup_bound :
    ∀ (d : ℕ) (U : Fin d → Submodule R M) (c : Fin d → ℕ),
      iSupIndep U →
      (∀ i, Module.uniformDim R (U i) ≤ (c i : ℕ∞)) →
      ∀ (k : ℕ) (W : Fin k → Submodule R M),
        (∀ j, W j ≤ ⨆ i, U i) →
        (∀ j, W j ≠ ⊥) →
        iSupIndep W →
        k ≤ ∑ i, c i
  | 0, U, _, _, _, 0, _, _, _, _ => by simp
  | 0, U, _, _, _, k + 1, W, hWle, hWne, _ => by
    exfalso
    have hbot : (⨆ i : Fin 0, U i) = ⊥ := by simp
    have h0 := hWle 0
    rw [hbot, le_bot_iff] at h0
    exact hWne 0 h0
  | d + 1, U, c, hUind, hUdim, k, W, hWle, hWne, hWind => by
    let E' : Submodule R M := ⨆ i : Fin d, U (Fin.castSucc i)
    let L : Submodule R M := U (Fin.last d)
    have hEL_eq : (⨆ i : Fin (d + 1), U i) = E' ⊔ L := by
      refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le ?_ ?_)
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · exact le_sup_right
        · exact le_sup_of_le_left (le_iSup (fun r : Fin d ↦ U (Fin.castSucc r)) i')
      · exact iSup_le fun i' ↦ le_iSup U (Fin.castSucc i')
      · exact le_iSup U (Fin.last d)
    have hEL_disj : Disjoint E' L := by
      refine (hUind (Fin.last d)).symm.mono_left ?_
      refine iSup_le fun i' ↦ ?_
      exact le_iSup₂ (f := fun r (_ : r ≠ Fin.last d) ↦ U r)
        (Fin.castSucc i') (Fin.castSucc_ne_last i')
    let f : E' × L →ₗ[R] M :=
      (E'.subtype.coprod L.subtype)
    have hf_inj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨⟨x, hxE'⟩, ⟨y, hyL⟩⟩ hxy
      rw [LinearMap.mem_ker] at hxy
      change x + y = 0 at hxy
      have hy_eq : y = -x := eq_neg_of_add_eq_zero_right hxy
      have hyE' : y ∈ E' := hy_eq ▸ E'.neg_mem hxE'
      have hy0 : y = 0 :=
        (Submodule.mem_bot R).mp ((disjoint_iff.mp hEL_disj) ▸ ⟨hyE', hyL⟩)
      have hx0 : x = 0 := by
        rw [hy0, add_zero] at hxy
        exact hxy
      ext <;> simp [hx0, hy0]
    have hrange_eq : LinearMap.range f = E' ⊔ L := by
      refine le_antisymm ?_ (sup_le ?_ ?_)
      · rintro _ ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, rfl⟩
        exact Submodule.add_mem_sup hx hy
      · intro x hx
        exact ⟨(⟨x, hx⟩, 0), add_zero x⟩
      · intro y hy
        exact ⟨(0, ⟨y, hy⟩), zero_add y⟩
    let e : (E' × L) ≃ₗ[R] ↥(⨆ i : Fin (d + 1), U i) :=
      (LinearEquiv.ofInjective f hf_inj).trans
        (LinearEquiv.ofEq _ _ (hrange_eq.trans hEL_eq.symm))
    have hE'_dim : Module.uniformDim R E' ≤ ∑ i : Fin d, (c (Fin.castSucc i) : ℕ∞) := by
      rw [Module.uniformDim_le_iff]
      intro m hm
      rcases hm with ⟨W', hW'ne, hW'ind⟩
      have hle := hasIndependentSubmodulesOfCard_fin_iSup_bound d
        (fun i ↦ U (Fin.castSucc i)) (fun i ↦ c (Fin.castSucc i))
        (hUind.comp (Fin.castSucc_injective d))
        (fun i ↦ hUdim (Fin.castSucc i))
        m
        (fun j ↦ (W' j).map E'.subtype)
        (fun j ↦ Submodule.map_subtype_le E' (W' j))
        (fun j ↦ map_ne_bot_of_injective E'.subtype E'.injective_subtype (hW'ne j))
        (LinearMap.iSupIndep_map E'.subtype E'.injective_subtype hW'ind)
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hle
    have hprod_dim : Module.uniformDim R ↥(⨆ i : Fin (d + 1), U i) ≤
        ((∑ i : Fin d, c (Fin.castSucc i)) + c (Fin.last d) : ℕ) := by
      rw [← e.uniformDim_eq, Module.uniformDim_prod, Nat.cast_add]
      exact add_le_add (by simpa using hE'_dim) (hUdim (Fin.last d))
    have hk_ind : Module.HasIndependentSubmodulesOfCard R ↥(⨆ i : Fin (d + 1), U i) k := by
      refine ⟨fun j ↦ (W j).comap (⨆ i : Fin (d + 1), U i).subtype, fun j hbot ↦ ?_, ?_⟩
      · dsimp only at hbot
        have hmap := Submodule.map_comap_subtype (⨆ i : Fin (d + 1), U i) (W j)
        rw [hbot, Submodule.map_bot, inf_of_le_right (hWle j)] at hmap
        exact hWne j hmap.symm
      · refine iSupIndep_of_map_injective
          (⨆ i : Fin (d + 1), U i).subtype (⨆ i : Fin (d + 1), U i).injective_subtype ?_
        have hmap :
            (fun j ↦ ((W j).comap (⨆ i : Fin (d + 1), U i).subtype).map
              (⨆ i : Fin (d + 1), U i).subtype) = W := by
          ext j
          rw [Submodule.map_comap_subtype, inf_of_le_right (hWle j)]
        rw [hmap]
        exact hWind
    have hkle := (Module.le_uniformDim_of_hasIndependentSubmodulesOfCard hk_ind).trans hprod_dim
    rw [Fin.sum_univ_castSucc]
    exact Nat.cast_le.mp hkle

private lemma exists_disjoint_unbounded_submodule_of_uniformDim_eq_top
    (hfg : Module.HasFiniteGoldieDim R M) {P : Submodule R M}
    (hP : Module.uniformDim R P = ⊤) :
    ∃ A B : Submodule R M, A ≤ P ∧ B ≤ P ∧ A ≠ ⊥ ∧ Disjoint A B ∧ Module.uniformDim R B = ⊤ := by
  by_contra hno
  push Not at hno
  have hP2 : Module.HasIndependentSubmodulesOfCard R P 2 := by
    by_contra hnot2
    have hle : Module.uniformDim R P ≤ 1 := by
      rw [Module.uniformDim_le_iff]
      intro n hn
      by_contra! hgt
      have h2le : 2 ≤ n := by exact_mod_cast Order.add_one_le_of_lt hgt
      exact hnot2 (hn.anti h2le)
    rw [hP] at hle
    exact absurd hle (by decide)
  rcases Module.hasIndependentSubmodulesOfCard_two_iff.mp hP2 with ⟨I₀, J₀, hI₀, hJ₀, hI₀J₀⟩
  let A₀ : Submodule R M := I₀.map P.subtype
  let B₀ : Submodule R M := J₀.map P.subtype
  have hA₀_le : A₀ ≤ P := Submodule.map_subtype_le P I₀
  have hB₀_le : B₀ ≤ P := Submodule.map_subtype_le P J₀
  have hA₀_ne : A₀ ≠ ⊥ := map_ne_bot_of_injective P.subtype P.injective_subtype hI₀
  have hB₀_ne : B₀ ≠ ⊥ := map_ne_bot_of_injective P.subtype P.injective_subtype hJ₀
  have hA₀B₀ : Disjoint A₀ B₀ := by
    rw [disjoint_iff]
    have hmap := Submodule.map_inf P.subtype P.injective_subtype (p := I₀) (q := J₀)
    rw [disjoint_iff.mp hI₀J₀, Submodule.map_bot] at hmap
    exact hmap.symm
  have hA₀_fin : Module.uniformDim R A₀ ≠ ⊤ := hno B₀ A₀ hB₀_le hA₀_le hB₀_ne hA₀B₀.symm
  have hB₀_fin : Module.uniformDim R B₀ ≠ ⊤ := hno A₀ B₀ hA₀_le hB₀_le hA₀_ne hA₀B₀
  let StepType (n : ℕ) :=
    { U : Fin n → Submodule R M //
      (∀ i, U i ≤ P) ∧ (∀ i, U i ≠ ⊥) ∧ (∀ i, Module.uniformDim R (U i) ≠ ⊤) ∧ iSupIndep U }
  let step : ∀ n : ℕ, StepType (n + 2) := Nat.rec
    ⟨![A₀, B₀],
      fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by fin_cases i <;> assumption,
      fun i ↦ by fin_cases i <;> assumption,
      (iSupIndep_pair (i := 0) (j := 1) (by decide)
        (fun k ↦ by fin_cases k <;> simp)).mpr hA₀B₀⟩
    (fun m ih ↦ by
      rcases ih with ⟨U, hUle, hUne, hUfin, hUind⟩
      let S : Submodule R M := ⨆ i, U i
      have hSle : S ≤ P := iSup_le hUle
      have hS_not_ess : ¬ TauCeti.IsEssential (S.comap P.subtype) := by
        intro hess
        have hdim_eq : Module.uniformDim R (S.comap P.subtype) = Module.uniformDim R P :=
          isEssential_uniformDim_eq hess
        have hrange_S : LinearMap.range (P.subtype.comp (S.comap P.subtype).subtype) = S := by
          rw [LinearMap.range_comp, Submodule.range_subtype,
            Submodule.map_comap_subtype, inf_of_le_right hSle]
        let eS : S.comap P.subtype ≃ₗ[R] S :=
          (LinearEquiv.ofInjective
            (P.subtype.comp (S.comap P.subtype).subtype)
            (P.injective_subtype.comp (S.comap P.subtype).injective_subtype)).trans
            (LinearEquiv.ofEq _ _ hrange_S)
        have hS_top : Module.uniformDim R S = ⊤ := by
          rw [← eS.uniformDim_eq, hdim_eq, hP]
        let N₀ : ℕ := ∑ i : Fin (m + 2), (Module.uniformDim R (U i)).toNat
        have hS_no_succ : ¬ Module.HasIndependentSubmodulesOfCard R S (N₀ + 1) := by
          rintro ⟨W, hWne, hWind⟩
          have hle := hasIndependentSubmodulesOfCard_fin_iSup_bound (m + 2) U
            (fun i ↦ (Module.uniformDim R (U i)).toNat) hUind
            (fun i ↦ (ENat.natCast_toNat (hUfin i)).symm.le)
            (N₀ + 1)
            (fun j ↦ (W j).map S.subtype)
            (fun j ↦ Submodule.map_subtype_le S (W j))
            (fun j ↦ map_ne_bot_of_injective S.subtype S.injective_subtype (hWne j))
            (LinearMap.iSupIndep_map S.subtype S.injective_subtype hWind)
          omega
        have hS_le_N₀ : Module.uniformDim R S ≤ (N₀ : ℕ∞) := by
          rw [Module.uniformDim_le_iff]
          intro r hr
          by_contra! hgt
          have hsucc : N₀ + 1 ≤ r := by exact_mod_cast Order.add_one_le_of_lt hgt
          exact hS_no_succ (hr.anti hsucc)
        rw [hS_top, top_le_iff] at hS_le_N₀
        exact ENat.top_ne_natCast N₀ hS_le_N₀.symm
      rw [TauCeti.isEssential_iff] at hS_not_ess
      push Not at hS_not_ess
      let K : Submodule R P := Classical.choose hS_not_ess
      have hSK_inf : S.comap P.subtype ⊓ K = ⊥ := (Classical.choose_spec hS_not_ess).1
      have hKne : K ≠ ⊥ := (Classical.choose_spec hS_not_ess).2
      let K' : Submodule R M := K.map P.subtype
      have hK'_le : K' ≤ P := Submodule.map_subtype_le P K
      have hK'_ne : K' ≠ ⊥ := map_ne_bot_of_injective P.subtype P.injective_subtype hKne
      have hSK'_disj : Disjoint S K' := by
        rw [disjoint_iff, eq_bot_iff]
        rintro x ⟨hxS, hxK'⟩
        rcases hxK' with ⟨y, hyK, rfl⟩
        have hyS : y ∈ S.comap P.subtype := hxS
        have hy_bot : y ∈ (⊥ : Submodule R P) := hSK_inf ▸ ⟨hyS, hyK⟩
        rw [(Submodule.mem_bot R).mp hy_bot, map_zero]
        exact Submodule.zero_mem ⊥
      have hK'_fin : Module.uniformDim R K' ≠ ⊤ := by
        refine hno (U 0) K' (hUle 0) hK'_le (hUne 0) ?_
        exact hSK'_disj.mono_left (le_iSup U 0)
      let U' : Fin (m + 2 + 1) → Submodule R M :=
        Fin.snoc (α := fun _ ↦ Submodule R M) U K'
      refine ⟨U', ?_, ?_, ?_, ?_⟩
      · intro (i : Fin (m + 2 + 1))
        refine Fin.lastCases (motive := fun i ↦ U' i ≤ P)
          (by dsimp only [U']; rw [Fin.snoc_last]; exact hK'_le)
          (fun i' ↦ by dsimp only [U']; rw [Fin.snoc_castSucc]; exact hUle i') i
      · intro (i : Fin (m + 2 + 1))
        refine Fin.lastCases (motive := fun i ↦ U' i ≠ ⊥)
          (by dsimp only [U']; rw [Fin.snoc_last]; exact hK'_ne)
          (fun i' ↦ by dsimp only [U']; rw [Fin.snoc_castSucc]; exact hUne i') i
      · intro (i : Fin (m + 2 + 1))
        refine Fin.lastCases (motive := fun i ↦ Module.uniformDim R (U' i) ≠ ⊤)
          (by
            rw [(LinearEquiv.ofEq (U' (Fin.last (m + 2))) K'
              (by dsimp only [U']; rw [Fin.snoc_last])).uniformDim_eq]
            exact hK'_fin)
          (fun i' ↦ by
            rw [(LinearEquiv.ofEq (U' i'.castSucc) (U i')
              (by dsimp only [U']; rw [Fin.snoc_castSucc])).uniformDim_eq]
            exact hUfin i') i
      · intro (i : Fin (m + 2 + 1))
        refine Fin.lastCases
          (motive := fun i ↦ Disjoint (U' i) (⨆ (l : Fin (m + 2 + 1)) (_ : l ≠ i), U' l))
          ?_ (fun i' ↦ ?_) i
        · dsimp only [U']
          rw [Fin.snoc_last]
          have hsup : (⨆ (l : Fin (m + 2 + 1)) (_ : l ≠ Fin.last (m + 2)), U' l) ≤ S := by
            refine iSup₂_le fun l hl ↦ ?_
            refine Fin.lastCases
              (motive := fun l ↦ l ≠ Fin.last (m + 2) → U' l ≤ S)
              (fun hlast ↦ (hlast rfl).elim)
              (fun i' _ ↦ by dsimp only [U']; rw [Fin.snoc_castSucc]; exact le_iSup U i') l hl
          exact hSK'_disj.symm.mono_right hsup
        · dsimp only [U']
          rw [Fin.snoc_castSucc]
          have hsup : (⨆ (l : Fin (m + 2 + 1)) (_ : l ≠ Fin.castSucc i'), U' l) ≤
              K' ⊔ (⨆ (r : Fin (m + 2)) (_ : r ≠ i'), U r) := by
            refine iSup₂_le fun l hl ↦ ?_
            refine Fin.lastCases
              (motive := fun l ↦ l ≠ Fin.castSucc i' →
                U' l ≤ K' ⊔ (⨆ (r : Fin (m + 2)) (_ : r ≠ i'), U r))
              (fun _ ↦ by dsimp only [U']; rw [Fin.snoc_last]; exact le_sup_left)
              (fun r hr ↦ ?_) l hl
            have hne_r : r ≠ i' := fun h ↦ hr (congrArg Fin.castSucc h)
            dsimp only [U']
            rw [Fin.snoc_castSucc]
            exact le_sup_of_le_right (le_iSup₂ (f := fun s (_ : s ≠ i') ↦ U s) r hne_r)
          refine Disjoint.mono_right hsup ?_
          refine disjoint_sup_right_of_disjoint_sup_left (hUind i') ?_
          exact hSK'_disj.mono_left (sup_le (le_iSup U i') (iSup₂_le fun r _ ↦ le_iSup U r)))
  have hprefix : ∀ (m d : ℕ) (k : Fin (m + 2)),
      (step (m + d)).val ⟨k.val, by omega⟩ = (step m).val k := by
    intro m d
    induction d with
    | zero =>
      intro k
      rfl
    | succ d ih =>
      intro k
      have hcast : (⟨k.val, by omega⟩ : Fin (m + (d + 1) + 2)) =
          Fin.castSucc ⟨k.val, by omega⟩ := rfl
      rw [hcast]
      change Fin.snoc (α := fun _ ↦ Submodule R M) (step (m + d)).val _
        (Fin.castSucc ⟨k.val, by omega⟩) = (step m).val k
      rw [Fin.snoc_castSucc]
      exact ih k
  let f : ℕ → Submodule R M := fun n ↦ (step n).val (Fin.last (n + 1))
  refine (Module.hasFiniteGoldieDim_iff.mp hfg) ⟨f, fun n ↦ (step n).property.2.1 _, ?_⟩
  rw [iSupIndep_iff_supIndep]
  intro s
  let m : ℕ := s.sup id
  have hkm_all : ∀ k ∈ s, k ≤ m := fun k hk ↦ Finset.le_sup (f := id) hk
  have hsub_aux : ∀ (m₀ k d : ℕ) (hmd : m₀ = k + d) (hk : k + 1 < m₀ + 2),
      f k = (step m₀).val ⟨k + 1, hk⟩ := by
    intro m₀ k d hmd hk
    subst hmd
    have heq := hprefix k d (Fin.last (k + 1))
    have hfin_eq : (step (k + d)).val ⟨(Fin.last (k + 1)).val, by omega⟩ =
        (step (k + d)).val ⟨k + 1, hk⟩ := by
      congr 1
    exact (hfin_eq.symm.trans heq).symm
  have hsub : ∀ (k : ℕ) (hk : k ∈ s), f k = (step m).val ⟨k + 1, by
      have := hkm_all k hk
      omega⟩ := by
    intro k hk
    obtain ⟨d, hmd⟩ := Nat.exists_eq_add_of_le (hkm_all k hk)
    exact hsub_aux m k d hmd _
  let emb : Fin (s.card) ↪ Fin (m + 2) :=
    ⟨fun i ↦ ⟨(s.equivFin.symm i).val + 1, by
        have hk : (s.equivFin.symm i).val ≤ m := Finset.le_sup (f :=
            id) (s.equivFin.symm i).property
        omega⟩,
      fun i j h ↦ by
        have h1 : (s.equivFin.symm i).val = (s.equivFin.symm j).val := Nat.succ.inj (Fin.mk.inj h)
        exact s.equivFin.symm.injective (Subtype.ext h1)⟩
  have hfin_ind : (Finset.univ.map emb).SupIndep (step m).val :=
    (iSupIndep_iff_supIndep.mp (step m).property.2.2.2) _
  rw [Finset.supIndep_iff_disjoint_erase] at hfin_ind ⊢
  intro k hk
  have hkm : k ≤ m := Finset.le_sup (f := id) hk
  have hidx : ⟨k + 1, by omega⟩ ∈ Finset.univ.map emb :=
    Finset.mem_map.mpr
      ⟨s.equivFin ⟨k, hk⟩, Finset.mem_univ _,
        Fin.ext (by change (s.equivFin.symm (s.equivFin ⟨k, hk⟩)).val + 1 = k + 1; simp)⟩
  have hd := hfin_ind _ hidx
  rw [hsub k hk]
  refine hd.mono_right ?_
  refine Finset.sup_le fun j hj ↦ ?_
  have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
  have hj_mem : j ∈ s := (Finset.mem_erase.mp hj).2
  have hjm : j ≤ m := Finset.le_sup (f := id) hj_mem
  rw [hsub j hj_mem]
  refine Finset.le_sup (Finset.mem_erase.mpr ⟨?_, ?_⟩)
  · intro heq
    exact hjk (Nat.succ.inj (Fin.mk.inj heq))
  · exact Finset.mem_map.mpr
      ⟨s.equivFin ⟨j, hj_mem⟩, Finset.mem_univ _,
        Fin.ext (by change (s.equivFin.symm (s.equivFin ⟨j, hj_mem⟩)).val + 1 = j + 1; simp)⟩

variable (R M) in
/-- Over any ring $R$, a left $R$-module $M$ has finite Goldie dimension
(`Module.HasFiniteGoldieDim`) if and only if its Goldie uniform dimension is finite:
$\mathrm{udim}_R(M) < \top$. -/
theorem Module.hasFiniteGoldieDim_iff_uniformDim_lt_top :
    Module.HasFiniteGoldieDim R M ↔ Module.uniformDim R M < ⊤ := by
  refine ⟨fun hfg ↦ ?_, Module.hasFiniteGoldieDim_of_uniformDim_lt_top⟩
  by_contra hnot_lt
  rw [not_lt, top_le_iff] at hnot_lt
  have hex : ∀ P : Submodule R M, Module.uniformDim R P = ⊤ →
      ∃ A B : Submodule R M, A ≤ P ∧ B ≤ P ∧ A ≠ ⊥ ∧ Disjoint A B ∧ Module.uniformDim R B = ⊤ :=
    fun P hP ↦ exists_disjoint_unbounded_submodule_of_uniformDim_eq_top hfg hP
  have htop_dim : Module.uniformDim R (⊤ : Submodule R M) = ⊤ := by
    rw [Submodule.topEquiv.uniformDim_eq, hnot_lt]
  let pair : ℕ → { Q : Submodule R M × Submodule R M //
      Q.1 ≠ ⊥ ∧ Disjoint Q.1 Q.2 ∧ Module.uniformDim R Q.2 = ⊤ } :=
    Nat.rec
      (let h0 := hex ⊤ htop_dim
       ⟨(Classical.choose h0, Classical.choose (Classical.choose_spec h0)),
         (Classical.choose_spec (Classical.choose_spec h0)).2.2.1,
         (Classical.choose_spec (Classical.choose_spec h0)).2.2.2.1,
         (Classical.choose_spec (Classical.choose_spec h0)).2.2.2.2⟩)
      (fun _ ih ↦
        let hn := hex ih.val.2 ih.property.2.2
        ⟨(Classical.choose hn, Classical.choose (Classical.choose_spec hn)),
          (Classical.choose_spec (Classical.choose_spec hn)).2.2.1,
          (Classical.choose_spec (Classical.choose_spec hn)).2.2.2.1,
          (Classical.choose_spec (Classical.choose_spec hn)).2.2.2.2⟩)
  have hstep_le : ∀ n : ℕ,
      (pair (n + 1)).val.1 ≤ (pair n).val.2 ∧ (pair (n + 1)).val.2 ≤ (pair n).val.2 := fun n ↦
    ⟨(Classical.choose_spec (Classical.choose_spec (hex (pair n).val.2 (pair n).property.2.2))).1,
      (Classical.choose_spec (Classical.choose_spec (hex (pair n).val.2
          (pair n).property.2.2))).2.1⟩
  let f : ℕ → Submodule R M := fun n ↦ (pair n).val.1
  have hind_prefix : ∀ k : ℕ,
      Disjoint (⨆ n < k, f n) ((pair k).val.1 ⊔ (pair k).val.2) ∧ f k ⊓ (⨆ n < k, f n) = ⊥ := by
    intro k
    induction k with
    | zero =>
      have hbot : (⨆ n < 0, f n) = ⊥ := by simp
      rw [hbot]
      exact ⟨disjoint_bot_left, inf_bot_eq _⟩
    | succ k ih =>
      have hsup_succ : (⨆ n < k + 1, f n) = (⨆ n < k, f n) ⊔ f k := by
        refine le_antisymm (iSup₂_le fun n hn ↦ ?_) (sup_le ?_ ?_)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
          · exact le_sup_of_le_left (le_iSup₂ (f := fun r (_ : r < k) ↦ f r) n hlt)
          · exact le_sup_right
        · exact iSup₂_le fun n hn ↦
            le_iSup₂ (f := fun r (_ : r < k + 1) ↦ f r) n (Nat.lt_succ_of_lt hn)
        · exact le_iSup₂ (f := fun r (_ : r < k + 1) ↦ f r) k (Nat.lt_succ_self k)
      have hdisj_pk2 : Disjoint (pair k).val.2 ((⨆ n < k, f n) ⊔ (pair k).val.1) :=
        disjoint_sup_right_of_disjoint_sup_left
          (b := (pair k).val.1) (c := ⨆ n < k, f n)
          (pair k).property.2.1.symm
          (by rw [sup_comm]; exact ih.1.symm)
      have hdisj_all_pk2 : Disjoint (⨆ n < k + 1, f n) (pair k).val.2 := by
        rw [hsup_succ]
        exact hdisj_pk2.symm
      have hdisj_next : Disjoint (⨆ n < k + 1, f n) ((pair (k + 1)).val.1 ⊔ (pair (k + 1)).val.2) :=
        hdisj_all_pk2.mono_right (sup_le (hstep_le k).1 (hstep_le k).2)
      refine ⟨hdisj_next, ?_⟩
      exact disjoint_iff.mp (hdisj_all_pk2.symm.mono_left (hstep_le k).1)
  refine (Module.hasFiniteGoldieDim_iff.mp hfg) ⟨f, fun n ↦ (pair n).property.1, ?_⟩
  rw [iSupIndep_nat_iff]
  exact fun k ↦ (hind_prefix k).2

variable (R M N) in
/-- Over any ring $R$, the product $M \times N$ of two left $R$-modules has finite Goldie dimension
if and only if both $M$ and $N$ have finite Goldie dimension (T. Y. Lam, *Lectures on Modules and
Rings*, Corollary 6.10). -/
theorem Module.HasFiniteGoldieDim.prod_iff :
    Module.HasFiniteGoldieDim R (M × N) ↔
      Module.HasFiniteGoldieDim R M ∧ Module.HasFiniteGoldieDim R N := by
  have hadd : ∀ a b : ℕ∞, a + b < ⊤ ↔ a < ⊤ ∧ b < ⊤ := by
    intro a b
    cases a <;> cases b <;> simp
  rw [Module.hasFiniteGoldieDim_iff_uniformDim_lt_top,
    Module.hasFiniteGoldieDim_iff_uniformDim_lt_top,
    Module.hasFiniteGoldieDim_iff_uniformDim_lt_top,
    Module.uniformDim_prod, hadd]

end DirectSumUpperBoundAndAdditivity

section PiAndDirectSumAdditivity

/-- **Finite product additivity of Goldie uniform dimension**: for any finite index type $\iota$
and any family $(M_i)_{i \in \iota}$ of left modules over a ring $R$,
$\mathrm{udim}_R(\prod_{i \in \iota} M_i) = \sum_{i \in \iota} \mathrm{udim}_R(M_i)$. -/
theorem Module.uniformDim_pi {ι : Type*} [Fintype ι] (R : Type*) (M : ι → Type*) [Ring R]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.uniformDim R (∀ i, M i) = ∑ i, Module.uniformDim R (M i) := by
  induction hn : Fintype.card ι generalizing ι M with
  | zero =>
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have : Subsingleton (∀ i, M i) := ⟨fun f g ↦ funext fun i ↦ (hempty.false i).elim⟩
    simp
  | succ n ih =>
    let e : Option (ULift (Fin n)) ≃ ι :=
      (Equiv.optionCongr Equiv.ulift).trans
        ((finSuccEquiv n).symm.trans (Fintype.equivFinOfCardEq hn).symm)
    let eqv1 : (∀ i, M i) ≃ₗ[R] (∀ j : Option (ULift (Fin n)), M (e j)) :=
      (LinearEquiv.piCongrLeft R M e).symm
    let eqv2 : (∀ j : Option (ULift (Fin n)), M (e j)) ≃ₗ[R]
        M (e none) × (∀ k : ULift (Fin n), M (e (some k))) :=
      LinearEquiv.piOptionEquivProd R
    rw [eqv1.uniformDim_eq, eqv2.uniformDim_eq, Module.uniformDim_prod,
      ih (fun k ↦ M (e (some k))) (by simp),
      ← Fintype.sum_option (fun j ↦ Module.uniformDim R (M (e j))),
      Equiv.sum_comp e (fun i ↦ Module.uniformDim R (M i))]

/-- **Finite direct sum additivity of Goldie uniform dimension**: for any finite index type $\iota$
and any family $(M_i)_{i \in \iota}$ of left modules over a ring $R$,
$\mathrm{udim}_R(\bigoplus_{i \in \iota} M_i) = \sum_{i \in \iota} \mathrm{udim}_R(M_i)$. -/
theorem Module.uniformDim_finsupp {ι : Type*} [Fintype ι] (R : Type*) (M : ι → Type*) [Ring R]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] :
    Module.uniformDim R (Π₀ i, M i) = ∑ i, Module.uniformDim R (M i) :=
  (DirectSum.linearEquivFunOnFintype R ι M).uniformDim_eq.trans (Module.uniformDim_pi R M)

end PiAndDirectSumAdditivity

section Witnesses

/-- Concrete additivity witness on $\mathbb{Z} \times \mathbb{Z}$:
$\mathrm{udim}_{\mathbb{Z}}(\mathbb{Z} \times \mathbb{Z}) = 2$. -/
theorem Module.uniformDim_int_prod : Module.uniformDim ℤ (ℤ × ℤ) = 2 := by
  rw [Module.uniformDim_prod, ← Ring.leftUniformDim_def, Int.leftUniformDim_eq_one]
  decide

/-- Concrete finite-product additivity witness on $\mathbb{Z}^n$:
$\mathrm{udim}_{\mathbb{Z}}(\mathrm{Fin}\,n \to \mathbb{Z}) = n$. -/
theorem Module.uniformDim_fin_fun_int (n : ℕ) : Module.uniformDim ℤ (Fin n → ℤ) = n := by
  rw [Module.uniformDim_pi]
  simp [← Ring.leftUniformDim_def, Int.leftUniformDim_eq_one]

end Witnesses
