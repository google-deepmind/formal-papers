module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import PaperLib.GroupTheory.FiniteSimpleGroup.ScottLemma
public import PaperLib.GroupTheory.Finite.Gaschutz.EulerianFunction
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.GroupTheory.Perm.AlternatingEmbedding
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.GroupTheory.GroupAction.Free
import TauCeti.GroupTheory.Index.Comap

/-!
# Maximal Subgroups and Hall's Generating Rank of Direct Powers of Simple Groups

This module classifies the maximal subgroups of finite direct powers `Fin m → H` of a nonabelian
finite simple group $H$, proves Hall's exact Eulerian formula and logarithmic asymptotics for the
generating rank `Group.rank (Fin m → H)`, and derives consequences under standard Lean axioms for
minimal proper
indices and factorial direct powers of alternating groups $A_n$ ($n \ge 5$).

## Main declarations

- `Subgroup.productTypeMaximal`, `Subgroup.diagonalTypeMaximal`,
  `Subgroup.isCoatom_finPi_iff_of_isNonabelianSimple`,
  `Subgroup.natCard_isCoatom_index_finPi_of_isNonabelianSimple`:
  classification and index-wise enumeration of maximal subgroups of `Fin m → H`.
- `Group.minimalProperIndex_finPi`:
  invariance `Group.minimalProperIndex (Fin m → H) = Group.minimalProperIndex H` for `1 ≤ m`.
- `Group.rank_finPi_le_iff_of_isNonabelianSimple`,
  `Group.logb_le_rank_finPi_of_isNonabelianSimple`,
  `Group.rank_finPi_le_add_logb_of_isNonabelianSimple`,
  `Group.tendsto_rank_finPi_div_logb_of_isNonabelianSimple`:
  Hall's direct-power generating rank characterization, explicit logarithmic bounds, and limit.
- `Group.minimalProperIndex_alternatingGroup_sq_lt_card`,
  `Group.rank_finPi_factorial_alternatingGroup`, `Group.SatisfiesSubquadraticMinimalIndex`,
  `Group.satisfiesSubquadraticMinimalIndex_alternatingGroup`,
  `Group.not_satisfiesSubquadraticMinimalIndex_multiplicative_zmod`:
  point-stabilizer index bound $q(A_n)^2 < |A_n|$, exact rank $\mathrm{rk}(A_n^{n!}) = 3$ for
  every $n \ge 5$, and the subquadratic minimal-index predicate with alternating and prime-cyclic
  witnesses.

## References

* Michael Best, Alexander Lubotzky, *Random Non-Commutative Error-Correcting Codes*,
  arXiv:2610.38804 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Classification of Maximal Subgroups of Direct Powers -/

namespace Subgroup

section DirectPowerMaximalDefs

variable {H : Type*} [Group H] {m : ℕ}

/-- The *product-type subgroup* of `Fin m → H` obtained by pulling back `K ≤ H` along the `i`-th
coordinate projection. -/
def productTypeMaximal (i : Fin m) (K : Subgroup H) : Subgroup (Fin m → H) :=
  K.comap (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i)

/-- Definitional unfolding of `Subgroup.productTypeMaximal`. -/
theorem productTypeMaximal_def (i : Fin m) (K : Subgroup H) :
    productTypeMaximal i K = K.comap (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i) := rfl

@[simp, grind =]
theorem mem_productTypeMaximal_iff {i : Fin m} {K : Subgroup H} {f : Fin m → H} :
    f ∈ productTypeMaximal i K ↔ f i ∈ K := Iff.rfl

/-- The *diagonal-type subgroup* $D_{i,j,\alpha} = \{f : \mathrm{Fin}(m) \to H \mid f_j =
\alpha(f_i)\}$ of `Fin m → H` attached to coordinates `i, j : Fin m` and `α : MulAut H`. -/
def diagonalTypeMaximal (i j : Fin m) (α : MulAut H) : Subgroup (Fin m → H) where
  carrier := {f : Fin m → H | f j = α (f i)}
  one_mem' := by simp
  mul_mem' {f g} hf hg := by
    change f j * g j = α (f i * g i)
    rw [map_mul, hf, hg]
  inv_mem' {f} hf := by
    change (f j)⁻¹ = α (f i)⁻¹
    rw [map_inv, hf]

/-- Definitional unfolding of `Subgroup.diagonalTypeMaximal`. -/
theorem diagonalTypeMaximal_def (i j : Fin m) (α : MulAut H) :
    diagonalTypeMaximal i j α =
      { carrier := {f : Fin m → H | f j = α (f i)}
        one_mem' := by simp
        mul_mem' := fun {f g} hf hg ↦ by
          change f j * g j = α (f i * g i)
          rw [map_mul, hf, hg]
        inv_mem' := fun {f} hf ↦ by
          change (f j)⁻¹ = α (f i)⁻¹
          rw [map_inv, hf] } := rfl

@[simp, grind =]
theorem mem_diagonalTypeMaximal_iff {i j : Fin m} {α : MulAut H} {f : Fin m → H} :
    f ∈ diagonalTypeMaximal i j α ↔ f j = α (f i) := Iff.rfl

/-- `Subgroup.productTypeMaximal i K` has the same index in `Fin m → H` as `K` has in `H`. -/
@[simp]
theorem index_productTypeMaximal (i : Fin m) (K : Subgroup H) :
    (productTypeMaximal i K).index = K.index := by
  rw [productTypeMaximal_def]
  refine Subgroup.index_comap_of_surjective K fun h ↦
    ⟨MonoidHom.mulSingle (fun _ : Fin m ↦ H) i h, ?_⟩
  simp

/-- `Subgroup.productTypeMaximal i K` is maximal in `Fin m → H` iff `K` is maximal in `H`. -/
@[simp]
theorem isCoatom_productTypeMaximal_iff {i : Fin m} {K : Subgroup H} :
    IsCoatom (productTypeMaximal i K) ↔ IsCoatom K := by
  have hsurj : Function.Surjective (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i) := fun h ↦
    ⟨MonoidHom.mulSingle (fun _ : Fin m ↦ H) i h, by simp⟩
  constructor
  · intro hM
    refine ⟨fun htop ↦ hM.1 (by rw [productTypeMaximal_def, htop, Subgroup.comap_top]),
      fun L hKL ↦ ?_⟩
    have hlt : productTypeMaximal i K < productTypeMaximal i L :=
      lt_of_le_of_ne (Subgroup.comap_mono hKL.le) fun heq ↦ hKL.ne <| by
        rw [← Subgroup.map_comap_eq_self_of_surjective hsurj K,
          ← Subgroup.map_comap_eq_self_of_surjective hsurj L]
        exact congrArg (Subgroup.map _) heq
    have htop := hM.2 _ hlt
    rw [← Subgroup.map_comap_eq_self_of_surjective hsurj L, ← productTypeMaximal_def, htop]
    exact Subgroup.map_top_of_surjective _ hsurj
  · intro hK
    refine ⟨fun htop ↦ hK.1 <| by
        rw [← Subgroup.map_comap_eq_self_of_surjective hsurj K, ← productTypeMaximal_def, htop]
        exact Subgroup.map_top_of_surjective _ hsurj,
      fun M hKM ↦ ?_⟩
    let L : Subgroup H := M.comap (MonoidHom.mulSingle (fun _ : Fin m ↦ H) i)
    have hKL : K ≤ L := fun h hh ↦ hKM.le (by simp [hh])
    rcases eq_or_lt_of_le hKL with hEq | hlt
    · exfalso
      refine hKM.ne (le_antisymm hKM.le fun f hf ↦ ?_)
      let s : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i (f i)
      let r : Fin m → H := s⁻¹ * f
      have hr : r ∈ productTypeMaximal i K := by simp [r, s]
      have hrM : r ∈ M := hKM.le hr
      have hsM : s ∈ M := by
        have hfr : f * r⁻¹ = s := by simp [r]
        exact hfr ▸ M.mul_mem hf (M.inv_mem hrM)
      have hfiL : f i ∈ L := hsM
      exact hEq ▸ hfiL
    · have hLtop : L = ⊤ := hK.2 L hlt
      refine top_unique fun f _ ↦ ?_
      let s : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i (f i)
      let r : Fin m → H := s⁻¹ * f
      have hrM : r ∈ M := hKM.le (by simp [r, s])
      have hsM : s ∈ M := by
        have hm : f i ∈ L := hLtop.symm ▸ Subgroup.mem_top _
        exact hm
      have hsr : s * r = f := by simp [r]
      exact hsr ▸ M.mul_mem hsM hrM

/-- Symmetry of diagonal-type subgroups under swapping `(i, j)` and inverting `α`. -/
theorem diagonalTypeMaximal_symm (i j : Fin m) (α : MulAut H) :
    diagonalTypeMaximal j i α.symm = diagonalTypeMaximal i j α := by
  ext f
  simp only [mem_diagonalTypeMaximal_iff]
  exact ⟨fun h ↦ by rw [h, MulEquiv.apply_symm_apply],
    fun h ↦ by rw [h, MulEquiv.symm_apply_apply]⟩

/-- Injectivity of `Subgroup.productTypeMaximal` on pairs `(i, K)` when `K < ⊤`. -/
theorem productTypeMaximal_inj {i₁ i₂ : Fin m} {K₁ K₂ : Subgroup H}
    (hK₁ : K₁ < ⊤) (heq : productTypeMaximal i₁ K₁ = productTypeMaximal i₂ K₂) :
    i₁ = i₂ ∧ K₁ = K₂ := by
  have hi : i₁ = i₂ := by
    by_contra hne
    have hnot : ∃ x : H, x ∉ K₁ := by
      by_contra hall; push Not at hall
      exact hK₁.ne (top_unique fun x _ ↦ hall x)
    obtain ⟨x, hx⟩ := hnot
    let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i₁ x
    have hf₂ : f ∈ productTypeMaximal i₂ K₂ := by simp [f, Ne.symm hne]
    rw [← heq] at hf₂
    exact hx (by simpa [f] using hf₂)
  subst hi
  refine ⟨rfl, ?_⟩
  ext x
  have hiff := Subgroup.ext_iff.mp heq (MonoidHom.mulSingle (fun _ : Fin m ↦ H) i₁ x)
  simpa using hiff

/-- When `i ≠ j`, `Subgroup.diagonalTypeMaximal i j α` has index `Nat.card H` in `Fin m → H`. -/
theorem index_diagonalTypeMaximal {i j : Fin m} (hij : i ≠ j) (α : MulAut H) :
    (diagonalTypeMaximal i j α).index = Nat.card H := by
  let D := diagonalTypeMaximal i j α
  rw [Subgroup.index_eq_card]
  refine Nat.card_congr
    { toFun := Quotient.lift (fun f : Fin m → H ↦ α (f i) * (f j)⁻¹) fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ D := QuotientGroup.leftRel_apply.mp hab
        rw [mem_diagonalTypeMaximal_iff] at hmem
        have hbj : (a j)⁻¹ * b j = (α (a i))⁻¹ * α (b i) := by
          simpa [map_mul, map_inv] using hmem
        have h1 : α (a i) * ((a j)⁻¹ * b j) * (b j)⁻¹ =
            α (a i) * ((α (a i))⁻¹ * α (b i)) * (b j)⁻¹ := by rw [hbj]
        simpa [mul_assoc] using h1
      invFun := fun h ↦ QuotientGroup.mk (MonoidHom.mulSingle (fun _ : Fin m ↦ H) j h⁻¹)
      left_inv := fun q ↦ by
        obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective q
        apply QuotientGroup.eq.mpr
        change (MonoidHom.mulSingle (fun _ : Fin m ↦ H) j (α (f i) * (f j)⁻¹)⁻¹)⁻¹ * f ∈ D
        rw [mem_diagonalTypeMaximal_iff]
        simp [hij.symm, mul_assoc]
      right_inv := fun h ↦ by simp [hij] }

end DirectPowerMaximalDefs

section DirectPowerSimpleMaximal

variable {H : Type*} [Group H] {m : ℕ}

/-- When `i ≠ j` and `H` is nonabelian simple, `Subgroup.diagonalTypeMaximal i j α` is a maximal
subgroup of `Fin m → H`. -/
theorem isCoatom_diagonalTypeMaximal [hH : Group.IsNonabelianSimple H] {i j : Fin m}
    (hij : i ≠ j) (α : MulAut H) :
    IsCoatom (diagonalTypeMaximal i j α) := by
  let D := diagonalTypeMaximal i j α
  have : Nontrivial H := hH.toIsSimpleGroup.toNontrivial
  refine ⟨fun htop ↦ ?_, fun M hDM ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (1 : H)
    have hm : MonoidHom.mulSingle (fun _ : Fin m ↦ H) j x ∈ D := by
      change _ ∈ diagonalTypeMaximal i j α
      rw [htop]
      exact Subgroup.mem_top _
    rw [mem_diagonalTypeMaximal_iff] at hm
    exact hx (by simpa [hij.symm] using hm)
  · have hsurj_coord : ∀ l : Fin m, Function.Surjective (fun x : M ↦ x.val l) := fun l t ↦ by
      by_cases hlj : l = j
      · subst hlj
        let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i (α.symm t) *
          MonoidHom.mulSingle (fun _ : Fin m ↦ H) l t
        have hfD : f ∈ D := by simp [D, f, hij, hij.symm]
        exact ⟨⟨f, hDM.le hfD⟩, by simp [f, hij]⟩
      · by_cases hli : l = i
        · subst hli
          let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) l t *
            MonoidHom.mulSingle (fun _ : Fin m ↦ H) j (α t)
          have hfD : f ∈ D := by simp [D, f, hij, hij.symm]
          exact ⟨⟨f, hDM.le hfD⟩, by simp [f, hij.symm]⟩
        · let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) l t
          have hfD : f ∈ D := by
            rw [mem_diagonalTypeMaximal_iff]
            simp [f, Ne.symm hlj, Ne.symm hli]
          exact ⟨⟨f, hDM.le hfD⟩, by simp [f]⟩
    refine Subgroup.eq_top_of_surjective_pair_finPi M hsurj_coord fun a b hab ⟨u, v⟩ ↦ ?_
    by_cases hpair : (a = i ∧ b = j) ∨ (a = j ∧ b = i)
    · let p : (Fin m → H) →* H × H :=
        MonoidHom.prod (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i)
          (Pi.evalMonoidHom (fun _ : Fin m ↦ H) j)
      have h1 : Function.Surjective (fun x : M.map p ↦ x.val.1) := fun t ↦ by
        obtain ⟨⟨s, hs⟩, hst⟩ := hsurj_coord i t
        exact ⟨⟨p s, ⟨s, hs, rfl⟩⟩, hst⟩
      have h2 : Function.Surjective (fun x : M.map p ↦ x.val.2) := fun t ↦ by
        obtain ⟨⟨s, hs⟩, hst⟩ := hsurj_coord j t
        exact ⟨⟨p s, ⟨s, hs, rfl⟩⟩, hst⟩
      have hmap_top : M.map p = ⊤ := by
        rcases Subgroup.eq_top_or_exists_mulEquiv_of_subdirect_prod (M.map p) h1 h2 with
          htop | ⟨β, hβ⟩
        · exact htop
        · exfalso
          have hαeq : α = β := MulEquiv.ext fun t ↦ by
            let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i t *
              MonoidHom.mulSingle (fun _ : Fin m ↦ H) j (α t)
            have hfD : f ∈ D := by simp [D, f, hij, hij.symm]
            have hpM : p f ∈ M.map p := ⟨f, hDM.le hfD, rfl⟩
            have hrel := (hβ (p f)).mp hpM
            simpa [p, f, hij, hij.symm] using hrel
          refine hDM.ne (le_antisymm hDM.le fun g hg ↦ ?_)
          have hpM : p g ∈ M.map p := ⟨g, hg, rfl⟩
          have hrel := (hβ (p g)).mp hpM
          rw [← hαeq] at hrel
          exact hrel
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hm : (u, v) ∈ M.map p := hmap_top.symm ▸ Subgroup.mem_top _
        obtain ⟨s, hs, hsp⟩ := hm
        exact ⟨⟨s, hs⟩, hsp⟩
      · have hm : (v, u) ∈ M.map p := hmap_top.symm ▸ Subgroup.mem_top _
        obtain ⟨s, hs, hsp⟩ := hm
        refine ⟨⟨s, hs⟩, Prod.ext (congrArg Prod.snd hsp) (congrArg Prod.fst hsp)⟩
    · by_cases hai : a = i
      · subst hai
        have hbj : b ≠ j := fun h ↦ hpair (Or.inl ⟨rfl, h⟩)
        let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) a u *
          MonoidHom.mulSingle (fun _ : Fin m ↦ H) j (α u) *
          MonoidHom.mulSingle (fun _ : Fin m ↦ H) b v
        have hfD : f ∈ D := by simp [D, f, hij, hij.symm, hab, Ne.symm hbj]
        exact ⟨⟨f, hDM.le hfD⟩, Prod.ext (by simp [f, hij.symm, hab])
          (by simp [f, Ne.symm hab, hbj])⟩
      · by_cases haj : a = j
        · subst haj
          have hbi : b ≠ i := fun h ↦ hpair (Or.inr ⟨rfl, h⟩)
          let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i (α.symm u) *
            MonoidHom.mulSingle (fun _ : Fin m ↦ H) a u *
            MonoidHom.mulSingle (fun _ : Fin m ↦ H) b v
          have hfD : f ∈ D := by simp [D, f, hij, hij.symm, hab, Ne.symm hbi]
          exact ⟨⟨f, hDM.le hfD⟩, Prod.ext (by simp [f, hij, hab])
            (by simp [f, Ne.symm hab, hbi])⟩
        · by_cases hbi : b = i
          · subst hbi
            let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) a u *
              MonoidHom.mulSingle (fun _ : Fin m ↦ H) b v *
              MonoidHom.mulSingle (fun _ : Fin m ↦ H) j (α v)
            have hfD : f ∈ D := by simp [D, f, hij, hij.symm, Ne.symm hai, Ne.symm haj]
            exact ⟨⟨f, hDM.le hfD⟩, Prod.ext (by simp [f, hai, haj])
              (by simp [f, Ne.symm hai, hij.symm])⟩
          · by_cases hbj : b = j
            · subst hbj
              let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) a u *
                MonoidHom.mulSingle (fun _ : Fin m ↦ H) i (α.symm v) *
                MonoidHom.mulSingle (fun _ : Fin m ↦ H) b v
              have hfD : f ∈ D := by simp [D, f, hij, hij.symm, Ne.symm hai, Ne.symm haj]
              exact ⟨⟨f, hDM.le hfD⟩, Prod.ext (by simp [f, hai, haj])
                (by simp [f, Ne.symm haj, hij])⟩
            · let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) a u *
                MonoidHom.mulSingle (fun _ : Fin m ↦ H) b v
              have hfD : f ∈ D := by
                rw [mem_diagonalTypeMaximal_iff]
                simp [f, Ne.symm hai, Ne.symm haj, Ne.symm hbi, Ne.symm hbj]
              exact ⟨⟨f, hDM.le hfD⟩, Prod.ext (by simp [f, hab]) (by simp [f, Ne.symm hab])⟩

/-- Disjointness of product-type and diagonal-type subgroups when `K < ⊤` and `j₁ ≠ j₂`. -/
theorem productTypeMaximal_ne_diagonalTypeMaximal {i j₁ j₂ : Fin m} {K : Subgroup H}
    (hK : K < ⊤) (hj : j₁ ≠ j₂) (α : MulAut H) :
    productTypeMaximal i K ≠ diagonalTypeMaximal j₁ j₂ α := fun heq ↦ by
  have hnot : ∃ x : H, x ∉ K := by
    by_contra hall; push Not at hall
    exact hK.ne (top_unique fun x _ ↦ hall x)
  obtain ⟨x, hx⟩ := hnot
  by_cases hij₁ : i = j₁
  · subst hij₁
    let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i x *
      MonoidHom.mulSingle (fun _ : Fin m ↦ H) j₂ (α x)
    have hfD : f ∈ diagonalTypeMaximal i j₂ α := by simp [f, hj, hj.symm]
    rw [← heq] at hfD
    exact hx (by simpa [f, hj.symm] using hfD)
  · by_cases hij₂ : i = j₂
    · subst hij₂
      let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) j₁ (α.symm x) *
        MonoidHom.mulSingle (fun _ : Fin m ↦ H) i x
      have hfD : f ∈ diagonalTypeMaximal j₁ i α := by simp [f, hj, hj.symm]
      rw [← heq] at hfD
      exact hx (by simpa [f, hj] using hfD)
    · let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i x
      have hfD : f ∈ diagonalTypeMaximal j₁ j₂ α := by
        rw [mem_diagonalTypeMaximal_iff]
        simp [f, Ne.symm hij₁, Ne.symm hij₂]
      rw [← heq] at hfD
      exact hx (by simpa [f] using hfD)

/-- Injectivity of `Subgroup.diagonalTypeMaximal i j α` for ordered pairs `i < j` when `H` is
nontrivial. -/
theorem diagonalTypeMaximal_inj_of_lt [Nontrivial H]
    {i₁ j₁ i₂ j₂ : Fin m} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) {α₁ α₂ : MulAut H}
    (heq : diagonalTypeMaximal i₁ j₁ α₁ = diagonalTypeMaximal i₂ j₂ α₂) :
    i₁ = i₂ ∧ j₁ = j₂ ∧ α₁ = α₂ := by
  obtain ⟨x, hx⟩ := exists_ne (1 : H)
  have hset : ({i₁, j₁} : Set (Fin m)) = {i₂, j₂} := by
    ext l
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hl
      by_contra hnot
      push Not at hnot
      let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) l x
      have hf₂ : f ∈ diagonalTypeMaximal i₂ j₂ α₂ := by
        rw [mem_diagonalTypeMaximal_iff]
        simp [f, hnot.1.symm, hnot.2.symm]
      rw [← heq, mem_diagonalTypeMaximal_iff] at hf₂
      rcases hl with rfl | rfl
      · have hα₁ : α₁ x = 1 := by simpa [f, h₁.ne'] using hf₂.symm
        exact hx (α₁.map_eq_one_iff.mp hα₁)
      · exact hx (by simpa [f, h₁.ne] using hf₂)
    · intro hl
      by_contra hnot
      push Not at hnot
      let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) l x
      have hf₁ : f ∈ diagonalTypeMaximal i₁ j₁ α₁ := by
        rw [mem_diagonalTypeMaximal_iff]
        simp [f, hnot.1.symm, hnot.2.symm]
      rw [heq, mem_diagonalTypeMaximal_iff] at hf₁
      rcases hl with rfl | rfl
      · have hα₂ : α₂ x = 1 := by simpa [f, h₂.ne'] using hf₁.symm
        exact hx (α₂.map_eq_one_iff.mp hα₂)
      · exact hx (by simpa [f, h₂.ne] using hf₁)
  have hi₁ : i₁ ∈ ({i₂, j₂} : Set (Fin m)) := hset ▸ Set.mem_insert i₁ {j₁}
  have hj₁ : j₁ ∈ ({i₂, j₂} : Set (Fin m)) := hset ▸ Set.mem_insert_of_mem i₁ rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi₁ hj₁
  have hij_eq : i₁ = i₂ ∧ j₁ = j₂ := by
    rcases hi₁ with rfl | rfl <;> rcases hj₁ with rfl | rfl
    · exact absurd h₁ (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (h₁.trans h₂) (lt_irrefl _)
    · exact absurd h₁ (lt_irrefl _)
  rcases hij_eq with ⟨rfl, rfl⟩
  refine ⟨rfl, rfl, MulEquiv.ext fun t ↦ ?_⟩
  let f : Fin m → H := MonoidHom.mulSingle (fun _ : Fin m ↦ H) i₁ t *
    MonoidHom.mulSingle (fun _ : Fin m ↦ H) j₁ (α₁ t)
  have hf₁ : f ∈ diagonalTypeMaximal i₁ j₁ α₁ := by simp [f, h₁.ne, h₁.ne']
  rw [heq, mem_diagonalTypeMaximal_iff] at hf₁
  simpa [f, h₁.ne, h₁.ne'] using hf₁

/-- **Classification of maximal subgroups of direct powers of nonabelian simple groups.**
For any nonabelian simple group $H$, a subgroup $M \le (\mathrm{Fin}(m) \to H)$ is maximal
(`IsCoatom M`) if and only if either $M = \mathrm{productTypeMaximal}\,i\,K$ for some `i : Fin m`
and maximal $K < H$, or $M = \mathrm{diagonalTypeMaximal}\,i\,j\,\alpha$ for some `i < j` in
`Fin m` and $\alpha \in \mathrm{Aut}(H)$. -/
theorem isCoatom_finPi_iff_of_isNonabelianSimple [Group.IsNonabelianSimple H]
    {M : Subgroup (Fin m → H)} :
    IsCoatom M ↔
      (∃ (i : Fin m) (K : Subgroup H), IsCoatom K ∧ M = productTypeMaximal i K) ∨
        (∃ (i j : Fin m) (_ : i < j) (α : MulAut H), M = diagonalTypeMaximal i j α) := by
  constructor
  · intro hM
    by_cases hsurj_all : ∀ i : Fin m, Function.Surjective (fun x : M ↦ x.val i)
    · right
      have hnot_pair : ∃ i j : Fin m, i ≠ j ∧
          ¬ Function.Surjective (fun x : M ↦ (x.val i, x.val j)) := by
        by_contra hall
        push Not at hall
        exact hM.1 (Subgroup.eq_top_of_surjective_pair_finPi M hsurj_all hall)
      obtain ⟨i₀, j₀, hij₀, hnsur⟩ := hnot_pair
      let i : Fin m := min i₀ j₀
      let j : Fin m := max i₀ j₀
      have hij : i < j := by
        rcases lt_or_gt_of_ne hij₀ with hlt | hgt
        · simpa [i, j, min_eq_left hlt.le, max_eq_right hlt.le] using hlt
        · simpa [i, j, min_eq_right hgt.le, max_eq_left hgt.le] using hgt
      have hnsur' : ¬ Function.Surjective (fun x : M ↦ (x.val i, x.val j)) := by
        rcases lt_or_gt_of_ne hij₀ with hlt | hgt
        · simpa [i, j, min_eq_left hlt.le, max_eq_right hlt.le] using hnsur
        · intro hsur
          refine hnsur fun ⟨a, b⟩ ↦ ?_
          obtain ⟨x, hx⟩ := hsur (b, a)
          have h1 : x.val j₀ = b := by simpa [i, min_eq_right hgt.le] using congrArg Prod.fst hx
          have h2 : x.val i₀ = a := by simpa [j, max_eq_left hgt.le] using congrArg Prod.snd hx
          exact ⟨x, Prod.ext h2 h1⟩
      let p : (Fin m → H) →* H × H :=
        MonoidHom.prod (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i)
          (Pi.evalMonoidHom (fun _ : Fin m ↦ H) j)
      have h1 : Function.Surjective (fun x : M.map p ↦ x.val.1) := fun t ↦ by
        obtain ⟨⟨s, hs⟩, hst⟩ := hsurj_all i t
        exact ⟨⟨p s, ⟨s, hs, rfl⟩⟩, hst⟩
      have h2 : Function.Surjective (fun x : M.map p ↦ x.val.2) := fun t ↦ by
        obtain ⟨⟨s, hs⟩, hst⟩ := hsurj_all j t
        exact ⟨⟨p s, ⟨s, hs, rfl⟩⟩, hst⟩
      rcases Subgroup.eq_top_or_exists_mulEquiv_of_subdirect_prod (M.map p) h1 h2 with
        htop | ⟨α, hα⟩
      · exfalso
        refine hnsur' fun q ↦ ?_
        have hq : q ∈ M.map p := htop.symm ▸ Subgroup.mem_top q
        obtain ⟨s, hs, hsq⟩ := hq
        exact ⟨⟨s, hs⟩, hsq⟩
      · have hle : M ≤ diagonalTypeMaximal i j α := fun f hf ↦ by
          have hp : p f ∈ M.map p := ⟨f, hf, rfl⟩
          exact (hα (p f)).mp hp
        have hne_top : diagonalTypeMaximal i j α ≠ ⊤ :=
          (isCoatom_diagonalTypeMaximal hij.ne α).1
        have heq : M = diagonalTypeMaximal i j α := by
          rcases eq_or_lt_of_le hle with hEq | hlt
          · exact hEq
          · exact (hne_top (hM.2 _ hlt)).elim
        exact ⟨i, j, hij, α, heq⟩
    · left
      push Not at hsurj_all
      obtain ⟨i, hnsur⟩ := hsurj_all
      let K : Subgroup H := M.map (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i)
      have hKle : M ≤ productTypeMaximal i K := fun f hf ↦ ⟨f, hf, rfl⟩
      have hK_ne_top : K ≠ ⊤ := fun htop ↦ hnsur fun t ↦ by
        have ht : t ∈ K := htop.symm ▸ Subgroup.mem_top t
        obtain ⟨f, hf, hft⟩ := ht
        exact ⟨⟨f, hf⟩, hft⟩
      have hP_ne_top : productTypeMaximal i K ≠ ⊤ := fun htop ↦ hK_ne_top <| top_unique fun t _ ↦ by
        have hm : MonoidHom.mulSingle (fun _ : Fin m ↦ H) i t ∈ productTypeMaximal i K :=
          htop.symm ▸ Subgroup.mem_top _
        simpa using hm
      have hMeq : M = productTypeMaximal i K := by
        rcases eq_or_lt_of_le hKle with hEq | hlt
        · exact hEq
        · exact (hP_ne_top (hM.2 _ hlt)).elim
      exact ⟨i, K, isCoatom_productTypeMaximal_iff.mp (hMeq ▸ hM), hMeq⟩
  · rintro (⟨i, K, hK, rfl⟩ | ⟨i, j, hij, α, rfl⟩)
    · exact isCoatom_productTypeMaximal_iff.mpr hK
    · exact isCoatom_diagonalTypeMaximal hij.ne α

private lemma card_lt_pairs_fin (m : ℕ) :
    Fintype.card {p : Fin m × Fin m // p.1 < p.2} = m.choose 2 := by
  let Pairs := {p : Fin m × Fin m // p.1 < p.2}
  have hmin_pair : ∀ (a b : Fin m) (h : a < b) {hne : ({a, b} : Finset (Fin m)).Nonempty},
      ({a, b} : Finset (Fin m)).min' hne = a := fun a b h {hne} ↦
    le_antisymm (Finset.min'_le _ _ (by simp))
      (Finset.le_min' _ _ _ fun x hx ↦ by
        rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl
        · exact le_rfl
        · exact h.le)
  have hmax_pair : ∀ (a b : Fin m) (h : a < b) {hne : ({a, b} : Finset (Fin m)).Nonempty},
      ({a, b} : Finset (Fin m)).max' hne = b := fun a b h {hne} ↦
    le_antisymm
      (Finset.max'_le _ _ _ fun x hx ↦ by
        rcases (by simpa using hx : x = a ∨ x = b) with rfl | rfl
        · exact h.le
        · exact le_rfl)
      (Finset.le_max' _ _ (by simp))
  let e : Pairs ≃ Finset.powersetCard 2 (Finset.univ : Finset (Fin m)) :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨{i, j},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij.ne⟩⟩
      invFun := fun ⟨S, hS⟩ ↦ by
        have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
        have hne : S.Nonempty := Finset.card_pos.mp (by omega)
        refine ⟨(S.min' hne, S.max' hne), ?_⟩
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · rw [hmin_pair a b hlt, hmax_pair a b hlt]; exact hlt
        · have heqS : ({a, b} : Finset (Fin m)) = {b, a} := Finset.pair_comm a b
          simp_rw [heqS]
          rw [hmin_pair b a hgt, hmax_pair b a hgt]; exact hgt
      left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by
        apply Subtype.ext
        change (({i, j} : Finset (Fin m)).min' _, ({i, j} : Finset (Fin m)).max' _) = (i, j)
        rw [hmin_pair i j hij, hmax_pair i j hij]
      right_inv := fun ⟨S, hS⟩ ↦ by
        have hcard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
        apply Subtype.ext
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · change ({({a, b} : Finset (Fin m)).min' _,
            ({a, b} : Finset (Fin m)).max' _} : Finset (Fin m)) = {a, b}
          rw [hmin_pair a b hlt, hmax_pair a b hlt]
        · have heqS : ({a, b} : Finset (Fin m)) = {b, a} := Finset.pair_comm a b
          simp_rw [heqS]
          change ({({b, a} : Finset (Fin m)).min' _,
            ({b, a} : Finset (Fin m)).max' _} : Finset (Fin m)) = {b, a}
          rw [hmin_pair b a hgt, hmax_pair b a hgt] }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- **Exact counting formula for maximal subgroups of index `s` in `Fin m → H`.**
For a finite nonabelian simple group $H$ and any `m s : ℕ`, the number of maximal subgroups of
`Fin m → H` of index `s` equals
`m * m_s(H) + (if s = Nat.card H then m.choose 2 * Nat.card (MulAut H) else 0)`. -/
theorem natCard_isCoatom_index_finPi_of_isNonabelianSimple [Group.IsNonabelianSimple H] [Finite H]
    (m s : ℕ) :
    Nat.card {M : Subgroup (Fin m → H) | IsCoatom M ∧ M.index = s} =
      m * Nat.card {K : Subgroup H | IsCoatom K ∧ K.index = s} +
        if s = Nat.card H then m.choose 2 * Nat.card (MulAut H) else 0 := by
  classical
  cases nonempty_fintype H
  let _ : Fintype (Subgroup H) := .ofInjective _ SetLike.coe_injective
  let _ : Fintype (Subgroup (Fin m → H)) := .ofInjective _ SetLike.coe_injective
  let _ : Fintype (MulAut H) := .ofInjective (fun α : MulAut H ↦ (α : H → H)) DFunLike.coe_injective
  let PType := Fin m × {K : Subgroup H | IsCoatom K ∧ K.index = s}
  let Pairs := {p : Fin m × Fin m // p.1 < p.2}
  have : Nontrivial H := (inferInstance : IsSimpleGroup H).toNontrivial
  by_cases hs : s = Nat.card H
  · subst hs
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    let eSum : PType ⊕ (Pairs × MulAut H) ≃
        {M : Subgroup (Fin m → H) | IsCoatom M ∧ M.index = Nat.card H} :=
      Equiv.ofBijective
        (fun x ↦ match x with
          | Sum.inl ⟨i, ⟨K, hK⟩⟩ =>
            ⟨productTypeMaximal i K, isCoatom_productTypeMaximal_iff.mpr hK.1,
              by rw [index_productTypeMaximal, hK.2]⟩
          | Sum.inr ⟨⟨⟨i, j⟩, hij⟩, α⟩ =>
            ⟨diagonalTypeMaximal i j α, isCoatom_diagonalTypeMaximal hij.ne α,
              index_diagonalTypeMaximal hij.ne α⟩)
        ⟨by
          rintro (⟨i₁, ⟨K₁, hK₁⟩⟩ | ⟨⟨⟨i₁, j₁⟩, h₁⟩, α₁⟩)
            (⟨i₂, ⟨K₂, hK₂⟩⟩ | ⟨⟨⟨i₂, j₂⟩, h₂⟩, α₂⟩) heq
          · have hsub := congrArg Subtype.val heq
            obtain ⟨rfl, hKeq⟩ := productTypeMaximal_inj (lt_top_iff_ne_top.mpr hK₁.1.1) hsub
            exact congrArg Sum.inl (Prod.ext rfl (Subtype.ext hKeq))
          · exact (productTypeMaximal_ne_diagonalTypeMaximal (lt_top_iff_ne_top.mpr hK₁.1.1) h₂.ne
              α₂ (congrArg Subtype.val heq)).elim
          · exact (productTypeMaximal_ne_diagonalTypeMaximal (lt_top_iff_ne_top.mpr hK₂.1.1) h₁.ne
              α₁ (congrArg Subtype.val heq).symm).elim
          · obtain ⟨rfl, rfl, rfl⟩ := diagonalTypeMaximal_inj_of_lt h₁ h₂ (congrArg Subtype.val heq)
            rfl,
         fun ⟨M, hM, hidx⟩ ↦ by
          rcases isCoatom_finPi_iff_of_isNonabelianSimple.mp hM with
            ⟨i, K, hK, rfl⟩ | ⟨i, j, hij, α, rfl⟩
          · rw [index_productTypeMaximal] at hidx
            exact ⟨Sum.inl ⟨i, ⟨K, hK, hidx⟩⟩, rfl⟩
          · exact ⟨Sum.inr ⟨⟨⟨i, j⟩, hij⟩, α⟩, rfl⟩⟩
    rw [← Nat.card_congr eSum, Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Pairs), card_lt_pairs_fin]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hs h).elim, add_zero]
    let eProd : PType ≃ {M : Subgroup (Fin m → H) | IsCoatom M ∧ M.index = s} :=
      Equiv.ofBijective
        (fun ⟨i, ⟨K, hK⟩⟩ ↦
          ⟨productTypeMaximal i K, isCoatom_productTypeMaximal_iff.mpr hK.1,
            by rw [index_productTypeMaximal, hK.2]⟩)
        ⟨fun ⟨i₁, ⟨K₁, hK₁⟩⟩ ⟨i₂, ⟨K₂, hK₂⟩⟩ heq ↦ by
          obtain ⟨rfl, hKeq⟩ := productTypeMaximal_inj (lt_top_iff_ne_top.mpr hK₁.1.1)
            (congrArg Subtype.val heq)
          exact Prod.ext rfl (Subtype.ext hKeq),
         fun ⟨M, hM, hidx⟩ ↦ by
          rcases isCoatom_finPi_iff_of_isNonabelianSimple.mp hM with
            ⟨i, K, hK, rfl⟩ | ⟨i, j, hij, α, rfl⟩
          · rw [index_productTypeMaximal] at hidx
            exact ⟨⟨i, ⟨K, hK, hidx⟩⟩, rfl⟩
          · rw [index_diagonalTypeMaximal hij.ne] at hidx
            exact (hs hidx.symm).elim⟩
    rw [← Nat.card_congr eProd, Nat.card_prod, Nat.card_fin]

end DirectPowerSimpleMaximal

end Subgroup

namespace Group

/-- For any nontrivial finite group $H$ and $m \ge 1$, the minimal proper subgroup index of
`Fin m → H` equals that of $H$. -/
theorem minimalProperIndex_finPi (H : Type*) [Group H] [Finite H] [Nontrivial H]
    {m : ℕ} (hm : 1 ≤ m) :
    minimalProperIndex (Fin m → H) = minimalProperIndex H := by
  let i₀ : Fin m := ⟨0, hm⟩
  obtain ⟨K, hKlt, hKidx⟩ := exists_lt_top_index_eq_minimalProperIndex H
  have hle₁ : minimalProperIndex (Fin m → H) ≤ minimalProperIndex H := by
    have hlt : Subgroup.productTypeMaximal i₀ K < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
      hKlt.ne <| top_unique fun x _ ↦ by
        have hm' : MonoidHom.mulSingle (fun _ : Fin m ↦ H) i₀ x ∈
            Subgroup.productTypeMaximal i₀ K := htop.symm ▸ Subgroup.mem_top _
        simpa using hm'
    calc minimalProperIndex (Fin m → H)
        ≤ (Subgroup.productTypeMaximal i₀ K).index := minimalProperIndex_le_index hlt
      _ = K.index := Subgroup.index_productTypeMaximal i₀ K
      _ = minimalProperIndex H := hKidx
  have : Nontrivial (Fin m → H) :=
    let ⟨x, hx⟩ := exists_ne (1 : H)
    ⟨⟨MonoidHom.mulSingle (fun _ : Fin m ↦ H) i₀ x, 1, fun h ↦
      hx (by simpa using congrFun h i₀)⟩⟩
  obtain ⟨M, hMlt, hMidx⟩ := exists_lt_top_index_eq_minimalProperIndex (Fin m → H)
  have hex : ∃ i : Fin m, M.comap (MonoidHom.mulSingle (fun _ : Fin m ↦ H) i) < ⊤ := by
    by_contra hall
    have hall_top : ∀ l : Fin m, M.comap (MonoidHom.mulSingle (fun _ : Fin m ↦ H) l) = ⊤ :=
      fun l ↦ by
        by_contra hne
        exact hall ⟨l, lt_top_iff_ne_top.mpr hne⟩
    have hMtop : M = ⊤ := by
      have hgen : ∀ (l : Fin m) (t : H),
          MonoidHom.mulSingle (fun _ : Fin m ↦ H) l t ∈ M := fun l t ↦ by
        have hm' : t ∈ M.comap (MonoidHom.mulSingle (fun _ : Fin m ↦ H) l) :=
          (hall_top l).symm ▸ Subgroup.mem_top t
        exact hm'
      refine top_unique fun f _ ↦ ?_
      have hind : ∀ k ≤ m, (fun j : Fin m ↦ if j.val < k then f j else 1) ∈ M := by
        intro k hk
        induction k with
        | zero =>
          have h1 : (fun j : Fin m ↦ if j.val < 0 then f j else 1) = 1 := funext fun j ↦ by simp
          exact h1 ▸ M.one_mem
        | succ k ih =>
          let fk : Fin m → H := fun j ↦ if j.val < k then f j else 1
          have hfk : fk ∈ M := ih (by omega)
          let idx : Fin m := ⟨k, hk⟩
          have hmul : fk * MonoidHom.mulSingle (fun _ : Fin m ↦ H) idx (f idx) =
              (fun j : Fin m ↦ if j.val < k + 1 then f j else 1) := funext fun j ↦ by
            by_cases hjk : j.val < k
            · have hjne : j ≠ idx := Fin.ne_of_val_ne (by dsimp [idx]; omega)
              simp [fk, hjk, Nat.lt_succ_of_lt hjk, hjne]
            · by_cases hjeq : j = idx
              · subst hjeq
                simp [fk, idx]
              · have hjv : j.val ≠ k := fun hv ↦ hjeq (Fin.ext hv)
                have hjgt : ¬ j.val < k + 1 := by omega
                simp [fk, hjk, hjeq, hjgt]
          exact hmul ▸ M.mul_mem hfk (hgen idx (f idx))
      have hall_m := hind m le_rfl
      have heq_f : (fun j : Fin m ↦ if j.val < m then f j else 1) = f :=
        funext fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.isLt h
      exact heq_f ▸ hall_m
    exact hMlt.ne hMtop
  obtain ⟨i, hi_lt⟩ := hex
  have hle₂ : minimalProperIndex H ≤ minimalProperIndex (Fin m → H) :=
    calc minimalProperIndex H
        ≤ (M.comap (MonoidHom.mulSingle (fun _ : Fin m ↦ H) i)).index :=
          minimalProperIndex_le_index hi_lt
      _ ≤ M.index := Subgroup.index_comap_le M _
      _ = minimalProperIndex (Fin m → H) := hMidx
  exact le_antisymm hle₁ hle₂

end Group

/-! ### 2. Hall's Direct-Power Generating Rank Formula -/

namespace Group

section HallDirectPowerRank

open PaperLib.Group (eulerianRank eulerianRank_def eulerianCard_def eulerianRank_pos_iff_rank_le)

/-- Extending a generating `k`-tuple of a finite group `G` by an arbitrary `G`-element produces
`|G|` distinct generating `(k + 1)`-tuples, so `|G| * φ_k(G) ≤ φ_{k+1}(G)`. -/
theorem card_mul_eulerianRank_le_succ (G : Type*) [Group G] [Finite G] (k : ℕ) :
    Nat.card G * eulerianRank G k ≤ eulerianRank G (k + 1) := by
  classical
  cases nonempty_fintype G
  let snocGen : G × {x : Fin k → G // Subgroup.closure (Set.range x) = ⊤} →
      {x : Fin (k + 1) → G // Subgroup.closure (Set.range x) = ⊤} := fun p ↦
    ⟨Fin.snoc p.2.val p.1, top_unique <|
      p.2.property.symm.le.trans <| Subgroup.closure_mono fun _ ⟨i, hi⟩ ↦
        hi ▸ ⟨i.castSucc, by simp⟩⟩
  rw [eulerianRank_def, eulerianRank_def, eulerianCard_def, eulerianCard_def,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Fintype.card_prod]
  refine Fintype.card_le_of_injective snocGen fun ⟨g₁, ⟨x₁, _⟩⟩ ⟨g₂, ⟨x₂, _⟩⟩ heq ↦ ?_
  have hg : g₁ = g₂ := by simpa [snocGen] using congrFun (congrArg Subtype.val heq) (Fin.last k)
  have hx : x₁ = x₂ := funext fun i ↦ by
    simpa [snocGen] using congrFun (congrArg Subtype.val heq) i.castSucc
  subst hg hx
  rfl

/-- Iterating `card_mul_eulerianRank_le_succ`: for every `k d : ℕ`,
`Nat.card G ^ d * eulerianRank G k ≤ eulerianRank G (k + d)`. -/
theorem card_pow_mul_eulerianRank_le_add (G : Type*) [Group G] [Finite G] (k d : ℕ) :
    Nat.card G ^ d * eulerianRank G k ≤ eulerianRank G (k + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc Nat.card G ^ (d + 1) * eulerianRank G k
        = Nat.card G * (Nat.card G ^ d * eulerianRank G k) := by ring
      _ ≤ Nat.card G * eulerianRank G (k + d) := Nat.mul_le_mul_left _ ih
      _ ≤ eulerianRank G (k + d + 1) := card_mul_eulerianRank_le_succ G (k + d)
      _ = eulerianRank G (k + (d + 1)) := by rw [Nat.add_assoc]

/-- Every `k`-tuple generates a subgroup, so `eulerianRank G k ≤ Nat.card G ^ k` for finite `G`. -/
theorem eulerianRank_le_card_pow (G : Type*) [Group G] [Finite G] (k : ℕ) :
    eulerianRank G k ≤ Nat.card G ^ k := by
  classical
  cases nonempty_fintype G
  rw [eulerianRank_def, eulerianCard_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc Fintype.card {x : Fin k → G // Subgroup.closure (Set.range x) = ⊤}
      ≤ Fintype.card (Fin k → G) := Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = Fintype.card G ^ k := by rw [Fintype.card_fun, Fintype.card_fin]

variable {H : Type*} [Group H] [hH : Group.IsNonabelianSimple H] [Finite H]

open scoped PaperLib.Group in
/-- **Hall's direct-power generating rank criterion.**
For a finite nonabelian simple group $H$ and `m k : ℕ`, the direct power `Fin m → H` can be
generated by `k` elements (`Group.rank (Fin m → H) ≤ k`) if and only if $m$ does not exceed the
number of $\mathrm{Aut}(H)$-orbits of generating $k$-tuples of $H$, namely
`PaperLib.Group.eulerianRank H k / Nat.card (MulAut H)`. -/
theorem rank_finPi_le_iff_of_isNonabelianSimple (m k : ℕ) :
    Group.rank (Fin m → H) ≤ k ↔ m ≤ eulerianRank H k / Nat.card (MulAut H) := by
  classical
  cases nonempty_fintype H
  let _ : Fintype (MulAut H) := .ofInjective (fun α : MulAut H ↦ (α : H → H)) DFunLike.coe_injective
  let Ω := {x : Fin k → H // Subgroup.closure (Set.range x) = ⊤}
  let Orb := MulAction.orbitRel.Quotient (MulAut H) Ω
  have hAut_pos : 0 < Nat.card (MulAut H) := Nat.card_pos
  have hOrb_card : Fintype.card Orb = eulerianRank H k / Nat.card (MulAut H) := by
    have heq : eulerianRank H k = Fintype.card Orb * Nat.card (MulAut H) := by
      rw [eulerianRank_def, eulerianCard_def,
        Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (G := MulAut H) (X := Ω)
          IsCancelSMul.stabilizer_eq_bot),
        Nat.card_prod, Nat.card_eq_fintype_card (α := Orb)]
    rw [heq, Nat.mul_div_cancel _ hAut_pos]
  rw [← eulerianRank_pos_iff_rank_le (Fin m → H) k, eulerianRank_def, eulerianCard_def,
    Nat.card_pos_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, -⟩
    -- Transpose `g : Fin k → Fin m → H` to `row : Fin m → Ω` and check orbit-injectivity.
    have hrow_gen : ∀ i : Fin m, Subgroup.closure (Set.range (fun r : Fin k ↦ g r i)) = ⊤ :=
      fun i ↦ by
        have hmap := congrArg (Subgroup.map (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i)) hg
        have hsurj : Function.Surjective (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i) := fun t ↦
          ⟨MonoidHom.mulSingle (fun _ : Fin m ↦ H) i t, by simp⟩
        rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ hsurj] at hmap
        have hrange : (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i) '' Set.range g =
            Set.range (fun r : Fin k ↦ g r i) := by
          ext t; simp [Set.mem_range]
        rwa [hrange] at hmap
    let row : Fin m → Orb := fun i ↦ Quotient.mk _ ⟨fun r ↦ g r i, hrow_gen i⟩
    have hinj : Function.Injective row := fun i j hij ↦ by
      by_contra hne
      obtain ⟨α, hα⟩ := Quotient.exact hij
      have hα_pt : ∀ r : Fin k, α (g r j) = g r i := fun r ↦
        congrFun (congrArg Subtype.val hα) r
      have hle : Subgroup.closure (Set.range g) ≤ Subgroup.diagonalTypeMaximal j i α := by
        rw [Subgroup.closure_le]
        rintro _ ⟨r, rfl⟩
        exact (hα_pt r).symm
      rw [hg] at hle
      exact (Subgroup.isCoatom_diagonalTypeMaximal (Ne.symm hne) α).1 (top_unique hle)
    rw [← hOrb_card]
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective row hinj
  · intro hm
    rw [← hOrb_card] at hm
    have hemb : Nonempty (Fin m ↪ Orb) := by
      have hcard : Fintype.card (Fin m) ≤ Fintype.card Orb := by simpa using hm
      exact Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨emb⟩ := hemb
    let g : Fin k → Fin m → H := fun r i ↦ (emb i).out.val r
    refine ⟨⟨g, ?_⟩, inferInstance⟩
    let S : Subgroup (Fin m → H) := Subgroup.closure (Set.range g)
    have hsurj_coord : ∀ i : Fin m, Function.Surjective (fun s : S ↦ s.val i) := fun i t ↦ by
      have hmap : S.map (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i) = ⊤ := by
        rw [MonoidHom.map_closure]
        have hrange : (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i) '' Set.range g =
            Set.range (emb i).out.val := by
          ext u; simp [g, Set.mem_range]
        rw [hrange]
        exact (emb i).out.property
      have ht : t ∈ S.map (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i) :=
        hmap.symm ▸ Subgroup.mem_top t
      obtain ⟨f, hf, hft⟩ := ht
      exact ⟨⟨f, hf⟩, hft⟩
    refine Subgroup.eq_top_of_surjective_pair_finPi S hsurj_coord fun i j hij ↦ ?_
    by_contra hnsur
    let p : (Fin m → H) →* H × H :=
      MonoidHom.prod (Pi.evalMonoidHom (fun _ : Fin m ↦ H) i)
        (Pi.evalMonoidHom (fun _ : Fin m ↦ H) j)
    have h1 : Function.Surjective (fun x : S.map p ↦ x.val.1) := fun t ↦ by
      obtain ⟨⟨s, hs⟩, hst⟩ := hsurj_coord i t
      exact ⟨⟨p s, ⟨s, hs, rfl⟩⟩, hst⟩
    have h2 : Function.Surjective (fun x : S.map p ↦ x.val.2) := fun t ↦ by
      obtain ⟨⟨s, hs⟩, hst⟩ := hsurj_coord j t
      exact ⟨⟨p s, ⟨s, hs, rfl⟩⟩, hst⟩
    rcases Subgroup.eq_top_or_exists_mulEquiv_of_subdirect_prod (S.map p) h1 h2 with
      htop | ⟨α, hα⟩
    · refine hnsur fun q ↦ ?_
      have hq : q ∈ S.map p := htop.symm ▸ Subgroup.mem_top q
      obtain ⟨s, hs, hsq⟩ := hq
      exact ⟨⟨s, hs⟩, hsq⟩
    · have hsmul : α • (emb i).out = (emb j).out := Subtype.ext <| funext fun r ↦ by
        have hgS : g r ∈ S := Subgroup.subset_closure ⟨r, rfl⟩
        have hpS : p (g r) ∈ S.map p := ⟨g r, hgS, rfl⟩
        exact ((hα (p (g r))).mp hpS).symm
      have horb : emb j = emb i := by
        rw [← Quotient.out_eq (emb j), ← Quotient.out_eq (emb i)]
        exact Quotient.sound ⟨α, hsmul⟩
      exact hij (emb.injective horb).symm

/-- Strengthened logarithmic lower bound: for a finite nonabelian simple group $H$ and $m \ge 1$,
$\log_{|H|} m + \log_{|H|} |\mathrm{Aut}(H)| \le \mathrm{rk}(H^m)$. -/
theorem logb_add_logb_card_mulAut_le_rank_finPi_of_isNonabelianSimple
    {m : ℕ} (hm : 1 ≤ m) :
    Real.logb (Nat.card H) m + Real.logb (Nat.card H) (Nat.card (MulAut H)) ≤
      Group.rank (Fin m → H) := by
  have : Nontrivial H := hH.toIsSimpleGroup.toNontrivial
  have hH_gt1 : (1 : ℝ) < Nat.card H := by exact_mod_cast Finite.one_lt_card
  have hAut_pos : 0 < Nat.card (MulAut H) := Nat.card_pos
  let r := Group.rank (Fin m → H)
  have hm_le : m ≤ eulerianRank H r / Nat.card (MulAut H) :=
    (rank_finPi_le_iff_of_isNonabelianSimple (H := H) m r).mp le_rfl
  have hmul_le : m * Nat.card (MulAut H) ≤ Nat.card H ^ r :=
    calc m * Nat.card (MulAut H)
        ≤ (eulerianRank H r / Nat.card (MulAut H)) * Nat.card (MulAut H) :=
          Nat.mul_le_mul_right _ hm_le
      _ ≤ eulerianRank H r := Nat.div_mul_le_self _ _
      _ ≤ Nat.card H ^ r := eulerianRank_le_card_pow H r
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hAut_rpos : (0 : ℝ) < Nat.card (MulAut H) := by exact_mod_cast hAut_pos
  have hmul_rle : (m : ℝ) * Nat.card (MulAut H) ≤ (Nat.card H : ℝ) ^ r := by
    exact_mod_cast hmul_le
  have hlog := (Real.logb_le_logb hH_gt1 (mul_pos hm_pos hAut_rpos)
    (pow_pos ( zero_lt_one.trans hH_gt1 ) r)).mpr hmul_rle
  rw [Real.logb_mul hm_pos.ne' hAut_rpos.ne', Real.logb_pow,
    Real.logb_self_eq_one hH_gt1, mul_one] at hlog
  exact hlog

/-- Logarithmic lower bound: for a finite nonabelian simple group $H$ and $m \ge 1$,
$\log_{|H|} m \le \mathrm{rk}(H^m)$. -/
theorem logb_le_rank_finPi_of_isNonabelianSimple {m : ℕ} (hm : 1 ≤ m) :
    Real.logb (Nat.card H) m ≤ Group.rank (Fin m → H) := by
  have : Nontrivial H := hH.toIsSimpleGroup.toNontrivial
  have hH_gt1 : (1 : ℝ) < Nat.card H := by exact_mod_cast Finite.one_lt_card
  have hAut_ge1 : (1 : ℝ) ≤ Nat.card (MulAut H) := by exact_mod_cast Nat.card_pos
  have hnonneg : 0 ≤ Real.logb (Nat.card H) (Nat.card (MulAut H)) :=
    Real.logb_nonneg hH_gt1 hAut_ge1
  linarith [logb_add_logb_card_mulAut_le_rank_finPi_of_isNonabelianSimple (H := H) hm]

/-- Explicit logarithmic upper bound: for a finite nonabelian simple group $H$ and $m \ge 1$,
$\mathrm{rk}(H^m) \le \log_{|H|} m + \mathrm{rk}(H) + 1$. -/
theorem rank_finPi_le_add_logb_of_isNonabelianSimple {m : ℕ} (hm : 1 ≤ m) :
    (Group.rank (Fin m → H) : ℝ) ≤ Real.logb (Nat.card H) m + Group.rank H + 1 := by
  have : Nontrivial H := hH.toIsSimpleGroup.toNontrivial
  have hH_gt1 : (1 : ℝ) < Nat.card H := by exact_mod_cast Finite.one_lt_card
  have hAut_pos : 0 < Nat.card (MulAut H) := Nat.card_pos
  let d : ℕ := Nat.floor (Real.logb (Nat.card H) m) + 1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hlog_nonneg : 0 ≤ Real.logb (Nat.card H) m :=
    Real.logb_nonneg hH_gt1 (by exact_mod_cast hm)
  have hlog_lt_d : Real.logb (Nat.card H) m < d := by
    dsimp [d]
    push_cast
    exact Nat.lt_floor_add_one _
  have hm_lt_pow : m < Nat.card H ^ d := by
    have hrpow : (m : ℝ) < (Nat.card H : ℝ) ^ (d : ℝ) := by
      rw [← Real.rpow_logb (zero_lt_one.trans hH_gt1) hH_gt1.ne' hm_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt hH_gt1 hlog_lt_d
    rw [Real.rpow_natCast] at hrpow
    exact_mod_cast hrpow
  -- Show `Group.rank (Fin m → H) ≤ Group.rank H + d` using `eulerianRank H (rank H) ≥ |Aut H|`.
  have hphi_pos : 0 < eulerianRank H (Group.rank H) :=
    (eulerianRank_pos_iff_rank_le H (Group.rank H)).mpr le_rfl
  have hdvd : Nat.card (MulAut H) ∣ eulerianRank H (Group.rank H) := by
    rw [eulerianRank_def]
    exact PaperLib.MulAut.card_dvd_eulerianCard H (Fin (Group.rank H))
  have hAut_le_phi : Nat.card (MulAut H) ≤ eulerianRank H (Group.rank H) :=
    Nat.le_of_dvd hphi_pos hdvd
  have hpow_le : m * Nat.card (MulAut H) ≤ eulerianRank H (Group.rank H + d) :=
    calc m * Nat.card (MulAut H)
        ≤ Nat.card H ^ d * Nat.card (MulAut H) := Nat.mul_le_mul_right _ hm_lt_pow.le
      _ ≤ Nat.card H ^ d * eulerianRank H (Group.rank H) := Nat.mul_le_mul_left _ hAut_le_phi
      _ ≤ eulerianRank H (Group.rank H + d) :=
          card_pow_mul_eulerianRank_le_add H (Group.rank H) d
  have hm_le_div : m ≤ eulerianRank H (Group.rank H + d) / Nat.card (MulAut H) :=
    (Nat.le_div_iff_mul_le hAut_pos).mpr hpow_le
  have hrank_le : Group.rank (Fin m → H) ≤ Group.rank H + d :=
    (rank_finPi_le_iff_of_isNonabelianSimple (H := H) m (Group.rank H + d)).mpr hm_le_div
  have hd_le : (d : ℝ) ≤ Real.logb (Nat.card H) m + 1 := by
    dsimp [d]
    push_cast
    linarith [Nat.floor_le hlog_nonneg]
  have hrank_rle : (Group.rank (Fin m → H) : ℝ) ≤ (Group.rank H : ℝ) + d := by
    exact_mod_cast hrank_le
  linarith

variable (H) in
/-- **Asymptotic direct-power rank formula.**
For any finite nonabelian simple group $H$,
$\mathrm{rk}(H^m) / \log_{|H|} m \to 1$ as $m \to \infty$. -/
theorem tendsto_rank_finPi_div_logb_of_isNonabelianSimple :
    Filter.Tendsto (fun m : ℕ ↦ (Group.rank (Fin m → H) : ℝ) / Real.logb (Nat.card H) m)
      Filter.atTop (nhds 1) := by
  have : Nontrivial H := hH.toIsSimpleGroup.toNontrivial
  have hH_gt1 : (1 : ℝ) < Nat.card H := by exact_mod_cast Finite.one_lt_card
  have hlog_atTop : Filter.Tendsto (fun m : ℕ ↦ Real.logb (Nat.card H) m)
      Filter.atTop Filter.atTop :=
    (Real.tendsto_logb_atTop hH_gt1).comp tendsto_natCast_atTop_atTop
  have hconst_zero : Filter.Tendsto
      (fun m : ℕ ↦ ((Group.rank H : ℝ) + 1) / Real.logb (Nat.card H) m)
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hupper_lim : Filter.Tendsto
      (fun m : ℕ ↦ 1 + ((Group.rank H : ℝ) + 1) / Real.logb (Nat.card H) m)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add hconst_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    have hlog_pos : 0 < Real.logb (Nat.card H) m :=
      Real.logb_pos hH_gt1 (by exact_mod_cast (show 1 < m by omega))
    rw [le_div_iff₀ hlog_pos, one_mul]
    exact logb_le_rank_finPi_of_isNonabelianSimple (H := H) (by omega)
  · refine Filter.eventually_atTop.mpr ⟨2, fun m hm ↦ ?_⟩
    have hlog_pos : 0 < Real.logb (Nat.card H) m :=
      Real.logb_pos hH_gt1 (by exact_mod_cast (show 1 < m by omega))
    have hle := rank_finPi_le_add_logb_of_isNonabelianSimple (H := H) (m := m) (by omega)
    rw [div_le_iff₀ hlog_pos]
    have hrhs : (1 + ((Group.rank H : ℝ) + 1) / Real.logb (Nat.card H) m) *
        Real.logb (Nat.card H) m = Real.logb (Nat.card H) m + Group.rank H + 1 := by
      field_simp [hlog_pos.ne']
      ring
    linarith

end HallDirectPowerRank

end Group

/-! ### 3. standard Lean axioms Concrete Theorems for Alternating Groups -/

namespace Group

section AlternatingDirectPowers

private lemma isPretransitive_alternatingGroup_fin {n : ℕ} (hn : 3 ≤ n) :
    MulAction.IsPretransitive (alternatingGroup (Fin n)) (Fin n) := by
  refine ⟨fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact ⟨1, rfl⟩
  · obtain ⟨z, hzx, hzy⟩ : ∃ z : Fin n, z ≠ x ∧ z ≠ y := by
      have hcard : ({x, y} : Finset (Fin n))ᶜ.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty, ne_eq, Finset.compl_eq_empty_iff]
        intro huniv
        have hc := congrArg Finset.card huniv
        rw [Finset.card_pair hxy, Finset.card_univ, Fintype.card_fin] at hc
        omega
      obtain ⟨z, hz⟩ := hcard
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      exact ⟨z, hz.1, hz.2⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap y z * Equiv.swap x z
    have hσA : σ ∈ alternatingGroup (Fin n) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (Ne.symm hzy), Equiv.Perm.sign_swap (Ne.symm hzx)]
      decide
    refine ⟨⟨σ, hσA⟩, ?_⟩
    change (Equiv.swap y z * Equiv.swap x z) x = y
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- For every $n \ge 5$, the minimal proper subgroup index of $A_n$ satisfies
$q(A_n)^2 < |A_n|$. -/
theorem minimalProperIndex_alternatingGroup_sq_lt_card {n : ℕ} (hn : 5 ≤ n) :
    minimalProperIndex (alternatingGroup (Fin n)) ^ 2 <
      Nat.card (alternatingGroup (Fin n)) := by
  have h2sq : 2 * n ^ 2 < n.factorial := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [Nat.factorial_succ]
      have hsq : 2 * (k + 1) ^ 2 ≤ (k + 1) * (2 * k ^ 2) := by nlinarith
      nlinarith
  have htr : MulAction.IsPretransitive (alternatingGroup (Fin n)) (Fin n) :=
    isPretransitive_alternatingGroup_fin (by omega)
  let x₀ : Fin n := ⟨0, by omega⟩
  let S := MulAction.stabilizer (alternatingGroup (Fin n)) x₀
  have hS_idx : S.index = n := by
    rw [Subgroup.index_eq_card,
      ← Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (alternatingGroup (Fin n)) x₀),
      MulAction.orbit_eq_univ (alternatingGroup (Fin n)) x₀, Nat.card_coe_set_eq, Set.ncard_univ,
      Nat.card_fin]
  have hS_lt : S < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [htop, Subgroup.index_top] at hS_idx
    omega
  have hq_le : minimalProperIndex (alternatingGroup (Fin n)) ≤ n := by
    calc minimalProperIndex (alternatingGroup (Fin n))
        ≤ S.index := minimalProperIndex_le_index hS_lt
      _ = n := hS_idx
  have hnt : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
  have hmul : 2 * Nat.card (alternatingGroup (Fin n)) = n.factorial := by
    have := two_mul_nat_card_alternatingGroup (α := Fin n)
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hsq_le : minimalProperIndex (alternatingGroup (Fin n)) ^ 2 ≤ n ^ 2 :=
    Nat.pow_le_pow_left hq_le 2
  nlinarith

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (π : Equiv.Perm α) (u v : α) :
    π * Equiv.swap u v * π⁻¹ = Equiv.swap (π u) (π v) :=
  Equiv.ext fun x ↦ Equiv.congr_fun (Equiv.symm_trans_swap_trans u v π) x

private lemma closure_eq_top_of_threeCycles_zero_one {n : ℕ} (hn : 3 ≤ n)
    (H : Subgroup (alternatingGroup (Fin n)))
    (h3cyc : ∀ (m : ℕ), 2 ≤ m → ∀ (hmn : m < n),
      ∃ g ∈ H, (g : Equiv.Perm (Fin n)) =
        Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨m, hmn⟩ *
          Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) :
    H = ⊤ := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have h01u : ∀ u : Fin n, u ≠ f0 →
      ∃ g ∈ H, (g : Equiv.Perm (Fin n)) = Equiv.swap f0 u * Equiv.swap f0 f1 := fun u hu0 ↦ by
    by_cases hu1 : u = f1
    · subst hu1; exact ⟨1, H.one_mem, (Equiv.swap_mul_self f0 f1).symm⟩
    · have hv0 : u.val ≠ 0 := fun h ↦ hu0 (Fin.ext h)
      have hv1 : u.val ≠ 1 := fun h ↦ hu1 (Fin.ext h)
      exact h3cyc u.val (by omega) u.isLt
  have h0uv : ∀ u v : Fin n, u ≠ f0 → v ≠ f0 →
      ∃ g ∈ H, (g : Equiv.Perm (Fin n)) = Equiv.swap f0 u * Equiv.swap f0 v :=
    fun u v hu0 hv0 ↦ by
      obtain ⟨gu, hguH, hgu⟩ := h01u u hu0
      obtain ⟨gv, hgvH, hgv⟩ := h01u v hv0
      refine ⟨gu * gv⁻¹, H.mul_mem hguH (H.inv_mem hgvH), ?_⟩
      change (gu : Equiv.Perm (Fin n)) * (gv : Equiv.Perm (Fin n))⁻¹ = _
      rw [hgu, hgv, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, mul_assoc]
      rw [← mul_assoc (Equiv.swap f0 f1), Equiv.swap_mul_self, one_mul]
  have h0_swap : ∀ x y : Fin n, x ≠ y →
      ∃ u : Fin n, u ≠ f0 ∧ ∃ g ∈ H,
        (g : Equiv.Perm (Fin n)) = Equiv.swap x y * Equiv.swap f0 u := fun x y hxy ↦ by
    by_cases hx0 : x = f0
    · subst hx0
      exact ⟨y, Ne.symm hxy, 1, H.one_mem, (Equiv.swap_mul_self f0 y).symm⟩
    · by_cases hy0 : y = f0
      · subst hy0
        refine ⟨x, hx0, 1, H.one_mem, ?_⟩
        change (1 : Equiv.Perm (Fin n)) = Equiv.swap x f0 * Equiv.swap f0 x
        rw [Equiv.swap_comm f0 x, Equiv.swap_mul_self]
      · obtain ⟨g, hgH, hg⟩ := h0uv x y hx0 hy0
        refine ⟨x, hx0, g, hgH, hg.trans ?_⟩
        have hconj := perm_conj_swap (Equiv.swap f0 x) f0 y
        rw [Equiv.swap_inv, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hy0 (Ne.symm hxy)] at hconj
        have hm := congrArg (· * Equiv.swap f0 x) hconj
        simpa [mul_assoc] using hm
  have hpair_swaps : ∀ x y z w : Fin n, x ≠ y → z ≠ w →
      ∃ g ∈ H, (g : Equiv.Perm (Fin n)) = Equiv.swap x y * Equiv.swap z w :=
    fun x y z w hxy hzw ↦ by
      obtain ⟨u, hu0, g₁, hg₁H, hg₁⟩ := h0_swap x y hxy
      obtain ⟨v, hv0, g₂, hg₂H, hg₂⟩ := h0_swap w z (Ne.symm hzw)
      obtain ⟨g₃, hg₃H, hg₃⟩ := h0uv u v hu0 hv0
      refine ⟨g₁ * g₃ * g₂⁻¹, H.mul_mem (H.mul_mem hg₁H hg₃H) (H.inv_mem hg₂H), ?_⟩
      change (g₁ : Equiv.Perm (Fin n)) * (g₃ : Equiv.Perm (Fin n)) *
        (g₂ : Equiv.Perm (Fin n))⁻¹ = _
      rw [hg₁, hg₃, hg₂, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_comm w z]
      simp [mul_assoc]
  rw [eq_top_iff, ← alternatingGroup.closure_isThreeCycles_eq_top, Subgroup.closure_le]
  rintro ⟨g, hgA⟩ hg3
  obtain ⟨x, hx⟩ := hg3.isCycle.nonempty_supportFinset
  have heq := hg3.eq_swap_mul_swap_iff_mem_supportFinset.mpr hx
  have hgx : g x ≠ x := Equiv.Perm.mem_supportFinset_iff.mp hx
  have hggx : g (g x) ≠ g x := fun h ↦ hgx (g.injective h)
  obtain ⟨h, hhH, hh⟩ := hpair_swaps x (g x) (g x) (g (g x)) (Ne.symm hgx) (Ne.symm hggx)
  have hsub : h = ⟨g, hgA⟩ := Subtype.ext (hh.trans heq.symm)
  exact hsub ▸ hhH

private lemma natCard_perm_le_natCard_mulAut_alternatingGroup {n : ℕ} (hn : 4 ≤ n) :
    n.factorial ≤ Nat.card (MulAut (alternatingGroup (Fin n))) := by
  classical
  let A := alternatingGroup (Fin n)
  let _ : Fintype (MulAut A) := .ofInjective (fun α : MulAut A ↦ (α : A → A)) DFunLike.coe_injective
  let φ : Equiv.Perm (Fin n) →* MulAut A := MulAut.conjNormal
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro σ hσ
    rw [Subgroup.mem_bot]
    by_contra hne
    have hmove : ∃ a : Fin n, σ a ≠ a := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    obtain ⟨a, ha⟩ := hmove
    let b := σ a
    have hab : a ≠ b := ha.symm
    have hcomp : 2 ≤ (({a, b} : Finset (Fin n))ᶜ).card := by
      have hadd := Finset.card_add_card_compl ({a, b} : Finset (Fin n))
      rw [Finset.card_pair hab, Fintype.card_fin] at hadd
      omega
    obtain ⟨c, hc, d, hd, hcd⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < ({a, b} : Finset (Fin n))ᶜ.card)
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd
    let τ : Equiv.Perm (Fin n) := Equiv.swap a d * Equiv.swap a c
    have hτA : τ ∈ A := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (Ne.symm hd.1), Equiv.Perm.sign_swap (Ne.symm hc.1)]
      decide
    have hφσ : φ σ = 1 := MonoidHom.mem_ker.mp hσ
    have hconj_eq : σ * τ * σ⁻¹ = τ :=
      congrArg Subtype.val (MulEquiv.congr_fun hφσ ⟨τ, hτA⟩)
    have hcomm : σ * τ = τ * σ := eq_mul_of_mul_inv_eq hconj_eq
    have hvala := Equiv.Perm.ext_iff.mp hcomm a
    have hτa : τ a = c := by
      change (Equiv.swap a d * Equiv.swap a c) a = c
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hc.1 hcd]
    have hτb : τ b = b := by
      change (Equiv.swap a d * Equiv.swap a c) b = b
      rw [Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm hc.2),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hab) (Ne.symm hd.2)]
    simp only [Equiv.Perm.mul_apply, hτa, b, hτb] at hvala
    exact hc.1 (σ.injective hvala)
  calc n.factorial
      = Fintype.card (Equiv.Perm (Fin n)) := by rw [Fintype.card_perm, Fintype.card_fin]
    _ ≤ Fintype.card (MulAut A) := Fintype.card_le_of_injective φ hφ_inj
    _ = Nat.card (MulAut A) := (Nat.card_eq_fintype_card (α := MulAut A)).symm

private lemma formPerm_tail_mem_alternating {n : ℕ} (k : ℕ) (hk : k + 2 ≤ n)
    (hodd_len : Odd (n - k)) :
    let l : List (Fin n) := (List.finRange (n - k)).map
      (fun j : Fin (n - k) ↦ (⟨k + j.val, by omega⟩ : Fin n))
    l.formPerm ∈ alternatingGroup (Fin n) ∧
      (∀ x : Fin n, x.val < k → l.formPerm x = x) ∧
      (∀ j : ℕ, (hj : j + 1 < n - k) →
        l.formPerm ⟨k + j, by have := hj; omega⟩ = ⟨k + (j + 1), by have := hj; omega⟩) := by
  intro l
  have hl_nodup : l.Nodup :=
    (List.nodup_finRange (n - k)).map fun i j hij ↦ Fin.ext (by
      have := congrArg Fin.val hij; dsimp at this; omega)
  have hl_len : l.length = n - k := by simp [l]
  have hcyc : Equiv.Perm.IsCycle l.formPerm := List.isCycle_formPerm hl_nodup (by omega)
  have hnot_single : ∀ x : Fin n, l ≠ [x] := fun x hx ↦ by
    have := congrArg List.length hx; simp [hl_len] at this; omega
  have hsupp_card : l.formPerm.supportFinset.card = n - k := by
    rw [List.supportFinset_formPerm_of_nodup l hl_nodup hnot_single,
      List.toFinset_card_of_nodup hl_nodup, hl_len]
  have hmemA : l.formPerm ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, hcyc.sign, hsupp_card]
    obtain ⟨t, ht⟩ := hodd_len
    rw [ht, pow_add, pow_mul]
    norm_num
  refine ⟨hmemA, fun x hx ↦ List.formPerm_apply_of_notMem fun hm ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [l, List.mem_map] at hm
    obtain ⟨u, _, hu⟩ := hm
    have := congrArg Fin.val hu; dsimp at this; omega
  · have hget0 : l[j]'(by rw [hl_len]; omega) = (⟨k + j, by omega⟩ : Fin n) := by simp [l]
    have hget1 : l[j + 1]'(by rw [hl_len]; omega) = (⟨k + (j + 1), by omega⟩ : Fin n) := by
      simp [l]
    rw [← hget0, ← hget1]
    exact List.formPerm_apply_lt_getElem l hl_nodup j (by rw [hl_len]; exact hj)

private lemma closure_threeCycle_tailCycle_eq_alternating {n : ℕ} (hn : 5 ≤ n) :
    ∃ a b : alternatingGroup (Fin n),
      Subgroup.closure ({a, b} : Set (alternatingGroup (Fin n))) = ⊤ ∧
        orderOf b = 3 ∧ orderOf (a * b) ≠ 3 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := Fin.ne_of_val_ne (by dsimp [f0, f1]; omega)
  have h02 : f0 ≠ f2 := Fin.ne_of_val_ne (by dsimp [f0, f2]; omega)
  have h12 : f1 ≠ f2 := Fin.ne_of_val_ne (by dsimp [f1, f2]; omega)
  let σb : Equiv.Perm (Fin n) := Equiv.swap f0 f2 * Equiv.swap f0 f1
  have h3b : Equiv.Perm.IsThreeCycle σb :=
    Equiv.Perm.isThreeCycle_swap_mul_swap_same h02 h01 (Ne.symm h12)
  let b : alternatingGroup (Fin n) := ⟨σb, h3b.mem_alternatingGroup⟩
  have hb_ord : orderOf b = 3 := by rw [Subgroup.orderOf_mk, h3b.orderOf]
  have hσb_0 : σb f0 = f1 := by
    change (Equiv.swap f0 f2 * Equiv.swap f0 f1) f0 = f1
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm h01) h12]
  have hσb_1 : σb f1 = f2 := by
    change (Equiv.swap f0 f2 * Equiv.swap f0 f1) f1 = f2
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
  have hσb_2 : σb f2 = f0 := by
    change (Equiv.swap f0 f2 * Equiv.swap f0 f1) f2 = f0
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (Ne.symm h02) (Ne.symm h12),
      Equiv.swap_apply_right]
  have hσb_ge3 : ∀ x : Fin n, 3 ≤ x.val → σb x = x := fun x hx ↦ by
    have hx0 : x ≠ f0 := Fin.ne_of_val_ne (by dsimp [f0]; omega)
    have hx1 : x ≠ f1 := Fin.ne_of_val_ne (by dsimp [f1]; omega)
    have hx2 : x ≠ f2 := Fin.ne_of_val_ne (by dsimp [f2]; omega)
    change (Equiv.swap f0 f2 * Equiv.swap f0 f1) x = x
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx0 hx1,
      Equiv.swap_apply_of_ne_of_ne hx0 hx2]
  rcases Nat.even_or_odd n with heven | hodd
  · -- Even `n ≥ 6`: `a = (1, 2, ..., n - 1)`.
    have hn6 : 6 ≤ n := by obtain ⟨t, rfl⟩ := heven; omega
    have hodd_sub : Odd (n - 1) := by obtain ⟨t, rfl⟩ := heven; exact ⟨t - 1, by omega⟩
    let l : List (Fin n) := (List.finRange (n - 1)).map
      (fun j : Fin (n - 1) ↦ (⟨1 + j.val, by omega⟩ : Fin n))
    obtain ⟨hσaA, hσa_fix, hσa_step⟩ := formPerm_tail_mem_alternating 1 (by omega) hodd_sub
    let σa : Equiv.Perm (Fin n) := l.formPerm
    let a : alternatingGroup (Fin n) := ⟨σa, hσaA⟩
    have hσa_0 : σa f0 = f0 := hσa_fix f0 (by dsimp [f0]; omega)
    have hσa_1 : σa f1 = f2 := by simpa [f1, f2] using hσa_step 0 (by omega)
    have hgen : Subgroup.closure ({a, b} : Set (alternatingGroup (Fin n))) = ⊤ := by
      let H := Subgroup.closure ({a, b} : Set (alternatingGroup (Fin n)))
      have haH : a ∈ H := Subgroup.subset_closure (by simp)
      have hbH : b ∈ H := Subgroup.subset_closure (by simp)
      refine closure_eq_top_of_threeCycles_zero_one (by omega) H fun m hm2 hmn ↦ ?_
      induction m, hm2 using Nat.le_induction with
      | base => exact ⟨b, hbH, rfl⟩
      | succ k hk ih =>
        obtain ⟨ck, hckH, hck⟩ := ih (by omega)
        refine ⟨(b * (a * ck * a⁻¹) * b⁻¹)⁻¹,
          H.inv_mem (H.mul_mem (H.mul_mem hbH (H.mul_mem (H.mul_mem haH hckH) (H.inv_mem haH)))
            (H.inv_mem hbH)), ?_⟩
        change (σb * (σa * (ck : Equiv.Perm (Fin n)) * σa⁻¹) * σb⁻¹)⁻¹ =
          Equiv.swap f0 ⟨k + 1, hmn⟩ * Equiv.swap f0 f1
        rw [hck]
        have h1 : σa * (Equiv.swap f0 ⟨k, by omega⟩ * Equiv.swap f0 f1) * σa⁻¹ =
            (σa * Equiv.swap f0 ⟨k, by omega⟩ * σa⁻¹) * (σa * Equiv.swap f0 f1 * σa⁻¹) := by group
        have hσa_k : σa ⟨k, by omega⟩ = ⟨k + 1, hmn⟩ := by
          have hk_eq : (⟨k, by omega⟩ : Fin n) = ⟨1 + (k - 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hk1_eq : (⟨k + 1, hmn⟩ : Fin n) = ⟨1 + (k - 1 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hk_eq, hk1_eq]
          exact hσa_step (k - 1) (by omega)
        rw [h1, perm_conj_swap σa f0 ⟨k, by omega⟩, perm_conj_swap σa f0 f1, hσa_0, hσa_k, hσa_1]
        have h2 : σb * (Equiv.swap f0 ⟨k + 1, hmn⟩ * Equiv.swap f0 f2) * σb⁻¹ =
            (σb * Equiv.swap f0 ⟨k + 1, hmn⟩ * σb⁻¹) * (σb * Equiv.swap f0 f2 * σb⁻¹) := by group
        rw [h2, perm_conj_swap σb f0 ⟨k + 1, hmn⟩, perm_conj_swap σb f0 f2,
          hσb_0, hσb_2, hσb_ge3 ⟨k + 1, hmn⟩ (by dsimp; omega),
          mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
        have hk0 : (⟨k + 1, hmn⟩ : Fin n) ≠ f0 := Fin.ne_of_val_ne (by dsimp [f0]; omega)
        have hconj := perm_conj_swap (Equiv.swap f0 f1) f0 ⟨k + 1, hmn⟩
        rw [Equiv.swap_inv, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hk0 (Fin.ne_of_val_ne (by dsimp [f1]; omega))] at hconj
        have hm := congrArg (Equiv.swap f0 f1 * ·) hconj
        simpa [mul_assoc, Equiv.swap_comm f1 f0] using hm.symm
    have hab_ord : orderOf (a * b) ≠ 3 := fun hord3 ↦ by
      have hpow1 : (a * b) ^ 3 = 1 := hord3 ▸ pow_orderOf_eq_one (a * b)
      have hperm : ((σa * σb) ^ 3) f0 = f0 :=
        congrArg (fun x : alternatingGroup (Fin n) ↦ (x : Equiv.Perm (Fin n)) f0) hpow1
      have hab0 : (σa * σb) f0 = f2 := by rw [Equiv.Perm.mul_apply, hσb_0, hσa_1]
      have hab2 : (σa * σb) f2 = f0 := by rw [Equiv.Perm.mul_apply, hσb_2, hσa_0]
      have h3 : ((σa * σb) ^ 3) f0 = f2 := by
        change (σa * σb) ((σa * σb) ((σa * σb) f0)) = f2
        rw [hab0, hab2, hab0]
      exact h02.symm (h3.symm.trans hperm)
    exact ⟨a, b, hgen, hb_ord, hab_ord⟩
  · -- Odd `n ≥ 5`: `a = (2, 3, ..., n - 1)`.
    have hodd_sub : Odd (n - 2) := by obtain ⟨t, rfl⟩ := hodd; exact ⟨t - 1, by omega⟩
    let l : List (Fin n) := (List.finRange (n - 2)).map
      (fun j : Fin (n - 2) ↦ (⟨2 + j.val, by omega⟩ : Fin n))
    obtain ⟨hσaA, hσa_fix, hσa_step⟩ := formPerm_tail_mem_alternating 2 (by omega) hodd_sub
    let σa : Equiv.Perm (Fin n) := l.formPerm
    let a : alternatingGroup (Fin n) := ⟨σa, hσaA⟩
    have hσa_0 : σa f0 = f0 := hσa_fix f0 (by dsimp [f0]; omega)
    have hσa_1 : σa f1 = f1 := hσa_fix f1 (by dsimp [f1]; omega)
    have hgen : Subgroup.closure ({a, b} : Set (alternatingGroup (Fin n))) = ⊤ := by
      let H := Subgroup.closure ({a, b} : Set (alternatingGroup (Fin n)))
      have haH : a ∈ H := Subgroup.subset_closure (by simp)
      have hbH : b ∈ H := Subgroup.subset_closure (by simp)
      refine closure_eq_top_of_threeCycles_zero_one (by omega) H fun m hm2 hmn ↦ ?_
      induction m, hm2 using Nat.le_induction with
      | base => exact ⟨b, hbH, rfl⟩
      | succ k hk ih =>
        obtain ⟨ck, hckH, hck⟩ := ih (by omega)
        refine ⟨a * ck * a⁻¹, H.mul_mem (H.mul_mem haH hckH) (H.inv_mem haH), ?_⟩
        change σa * (ck : Equiv.Perm (Fin n)) * σa⁻¹ =
          Equiv.swap f0 ⟨k + 1, hmn⟩ * Equiv.swap f0 f1
        rw [hck]
        have h1 : σa * (Equiv.swap f0 ⟨k, by omega⟩ * Equiv.swap f0 f1) * σa⁻¹ =
            (σa * Equiv.swap f0 ⟨k, by omega⟩ * σa⁻¹) * (σa * Equiv.swap f0 f1 * σa⁻¹) := by group
        have hσa_k : σa ⟨k, by omega⟩ = ⟨k + 1, hmn⟩ := by
          have hk_eq : (⟨k, by omega⟩ : Fin n) = ⟨2 + (k - 2), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hk1_eq : (⟨k + 1, hmn⟩ : Fin n) = ⟨2 + (k - 2 + 1), by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hk_eq, hk1_eq]
          exact hσa_step (k - 2) (by omega)
        rw [h1, perm_conj_swap σa f0 ⟨k, by omega⟩, perm_conj_swap σa f0 f1, hσa_0, hσa_1, hσa_k]
    have hab_ord : orderOf (a * b) ≠ 3 := fun hord3 ↦ by
      have hpow1 : (a * b) ^ 3 = 1 := hord3 ▸ pow_orderOf_eq_one (a * b)
      have hperm : ((σa * σb) ^ 3) f0 = f0 :=
        congrArg (fun x : alternatingGroup (Fin n) ↦ (x : Equiv.Perm (Fin n)) f0) hpow1
      let f3 : Fin n := ⟨3, by omega⟩
      let f4 : Fin n := ⟨4, by omega⟩
      have hσa_2 : σa f2 = f3 := by simpa [f2, f3] using hσa_step 0 (by omega)
      have hσa_3 : σa f3 = f4 := by simpa [f3, f4] using hσa_step 1 (by omega)
      have hab0 : (σa * σb) f0 = f1 := by rw [Equiv.Perm.mul_apply, hσb_0, hσa_1]
      have hab1 : (σa * σb) f1 = f3 := by rw [Equiv.Perm.mul_apply, hσb_1, hσa_2]
      have hab3 : (σa * σb) f3 = f4 := by
        rw [Equiv.Perm.mul_apply, hσb_ge3 f3 (by dsimp [f3]; omega), hσa_3]
      have h3 : ((σa * σb) ^ 3) f0 = f4 := by
        change (σa * σb) ((σa * σb) ((σa * σb) f0)) = f4
        rw [hab0, hab1, hab3]
      have h40 : f4 ≠ f0 := Fin.ne_of_val_ne (by dsimp [f4, f0]; omega)
      exact h40 (h3.symm.trans hperm)
    exact ⟨a, b, hgen, hb_ord, hab_ord⟩

open scoped PaperLib.Group in
/-- **Exact generating rank of factorial direct powers of alternating groups.**
For every $n \ge 5$, the direct power `Fin n.factorial → alternatingGroup (Fin n)` has generating
rank exactly $3$. -/
theorem rank_finPi_factorial_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    Group.rank (Fin n.factorial → alternatingGroup (Fin n)) = 3 := by
  classical
  let A := alternatingGroup (Fin n)
  have hsimple : Group.IsNonabelianSimple A := alternatingGroup.isNonabelianSimple_fin hn
  have hnt : Nontrivial (Fin n) :=
    ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, Fin.ne_of_val_ne Nat.zero_ne_one⟩⟩
  have hmul_card : 2 * Nat.card A = n.factorial := by
    have := two_mul_nat_card_alternatingGroup (α := Fin n)
    rwa [Nat.card_perm, Nat.card_fin] at this
  have hfac_pos : 0 < n.factorial := Nat.factorial_pos n
  have hAut_ge : n.factorial ≤ Nat.card (MulAut A) :=
    natCard_perm_le_natCard_mulAut_alternatingGroup (by omega)
  have hnot_le_two : ¬ Group.rank (Fin n.factorial → A) ≤ 2 := by
    rw [rank_finPi_le_iff_of_isNonabelianSimple (H := A)]
    intro hle
    have hphi_le : PaperLib.Group.eulerianRank A 2 ≤ Nat.card A ^ 2 := eulerianRank_le_card_pow A 2
    have hdiv_le : PaperLib.Group.eulerianRank A 2 / Nat.card (MulAut A) ≤
        Nat.card A ^ 2 / n.factorial :=
      (Nat.div_le_div_right hphi_le).trans (Nat.div_le_div_left hAut_ge hfac_pos)
    have hfac_le : n.factorial ≤ Nat.card A ^ 2 / n.factorial := hle.trans hdiv_le
    have hmul_sq : n.factorial * n.factorial ≤ Nat.card A ^ 2 :=
      (Nat.le_div_iff_mul_le hfac_pos).mp hfac_le
    nlinarith [hmul_card]
  have hle_three : Group.rank (Fin n.factorial → A) ≤ 3 := by
    rw [rank_finPi_le_iff_of_isNonabelianSimple (H := A)]
    obtain ⟨a, b, hgen_ab, hb_ord, hab_ord⟩ := closure_threeCycle_tailCycle_eq_alternating hn
    let Ω₂ := {x : Fin 2 → A // Subgroup.closure (Set.range x) = ⊤}
    have hrange_pair : ∀ x y : A, Set.range ![x, y] = ({x, y} : Set A) := fun x y ↦ by
      ext z
      simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    let p₁ : Ω₂ := ⟨![a, b], by rw [hrange_pair]; exact hgen_ab⟩
    let p₂ : Ω₂ := ⟨![a, a * b], by
      rw [hrange_pair]
      refine top_unique (hgen_ab.symm.le.trans ((Subgroup.closure_le _).mpr ?_))
      intro z hz
      rcases (by simpa using hz : z = a ∨ z = b) with hza | hzb
      · rw [hza]
        exact Subgroup.subset_closure (Set.mem_insert a _)
      · rw [hzb]
        have ha' : a ∈ Subgroup.closure ({a, a * b} : Set A) :=
          Subgroup.subset_closure (Set.mem_insert a _)
        have hab' : a * b ∈ Subgroup.closure ({a, a * b} : Set A) :=
          Subgroup.subset_closure (Set.mem_insert_of_mem a rfl)
        simpa [mul_assoc] using (Subgroup.closure ({a, a * b} : Set A)).mul_mem
          ((Subgroup.closure ({a, a * b} : Set A)).inv_mem ha') hab'⟩
    let _ : Fintype (MulAut A) :=
      .ofInjective (fun α : MulAut A ↦ (α : A → A)) DFunLike.coe_injective
    let emb : Bool × MulAut A → Ω₂ := fun ⟨c, α⟩ ↦ cond c (α • p₁) (α • p₂)
    have hemb_inj : Function.Injective emb := by
      rintro ⟨c₁, α₁⟩ ⟨c₂, α₂⟩ heq
      cases c₁ <;> cases c₂
      · dsimp [emb] at heq
        exact Prod.ext rfl (IsCancelSMul.right_cancel α₁ α₂ p₂ heq)
      · exfalso
        have hsmul : α₁ • p₂ = α₂ • p₁ := heq
        have h1 : α₁ (a * b) = α₂ b := by
          have := congrFun (congrArg Subtype.val hsmul) 1
          rw [PaperLib.Group.coe_smul_generatingTuple,
            PaperLib.Group.coe_smul_generatingTuple] at this
          simpa [p₁, p₂] using this
        have hord_eq : orderOf (a * b) = orderOf b := by
          rw [← MulEquiv.orderOf_eq α₁ (a * b), h1, MulEquiv.orderOf_eq α₂ b]
        exact hab_ord (hord_eq.trans hb_ord)
      · exfalso
        have hsmul : α₁ • p₁ = α₂ • p₂ := heq
        have h1 : α₁ b = α₂ (a * b) := by
          have := congrFun (congrArg Subtype.val hsmul) 1
          rw [PaperLib.Group.coe_smul_generatingTuple,
            PaperLib.Group.coe_smul_generatingTuple] at this
          simpa [p₁, p₂] using this
        have hord_eq : orderOf b = orderOf (a * b) := by
          rw [← MulEquiv.orderOf_eq α₁ b, h1, MulEquiv.orderOf_eq α₂ (a * b)]
        exact hab_ord (hord_eq.symm.trans hb_ord)
      · dsimp [emb] at heq
        exact Prod.ext rfl (IsCancelSMul.right_cancel α₁ α₂ p₁ heq)
    have hphi2_ge : 2 * Nat.card (MulAut A) ≤ PaperLib.Group.eulerianRank A 2 := by
      rw [PaperLib.Group.eulerianRank_def, PaperLib.Group.eulerianCard_def,
        Nat.card_eq_fintype_card (α := Ω₂), Nat.card_eq_fintype_card (α := MulAut A)]
      calc 2 * Fintype.card (MulAut A)
          = Fintype.card (Bool × MulAut A) := by rw [Fintype.card_prod, Fintype.card_bool]
        _ ≤ Fintype.card Ω₂ := Fintype.card_le_of_injective emb hemb_inj
    have hphi3_ge : n.factorial * Nat.card (MulAut A) ≤ PaperLib.Group.eulerianRank A 3 :=
      calc n.factorial * Nat.card (MulAut A)
          = (2 * Nat.card A) * Nat.card (MulAut A) := by rw [hmul_card]
        _ = Nat.card A * (2 * Nat.card (MulAut A)) := by ring
        _ ≤ Nat.card A * PaperLib.Group.eulerianRank A 2 := Nat.mul_le_mul_left _ hphi2_ge
        _ ≤ PaperLib.Group.eulerianRank A 3 := card_mul_eulerianRank_le_succ A 2
    exact (Nat.le_div_iff_mul_le Nat.card_pos).mpr hphi3_ge
  exact le_antisymm hle_three (Nat.lt_of_not_le hnot_le_two)

end AlternatingDirectPowers

section SubquadraticMinimalIndex

/-- Subquadratic minimal proper index predicate: `minimalProperIndex H ^ 2 < Nat.card H`. -/
def SatisfiesSubquadraticMinimalIndex (H : Type*) [Group H] : Prop :=
  minimalProperIndex H ^ 2 < Nat.card H

theorem satisfiesSubquadraticMinimalIndex_def (H : Type*) [Group H] :
    SatisfiesSubquadraticMinimalIndex H = (minimalProperIndex H ^ 2 < Nat.card H) := rfl

@[simp, grind =]
theorem satisfiesSubquadraticMinimalIndex_iff {H : Type*} [Group H] :
    SatisfiesSubquadraticMinimalIndex H ↔ minimalProperIndex H ^ 2 < Nat.card H := Iff.rfl

/-- `Group.SatisfiesSubquadraticMinimalIndex` is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.satisfiesSubquadraticMinimalIndex_iff {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) : SatisfiesSubquadraticMinimalIndex G ↔ SatisfiesSubquadraticMinimalIndex H := by
  rw [Group.satisfiesSubquadraticMinimalIndex_iff, Group.satisfiesSubquadraticMinimalIndex_iff,
    e.minimalProperIndex_eq, Nat.card_congr e.toEquiv]

/-- Every alternating group `alternatingGroup (Fin n)` with `5 ≤ n` satisfies
`Group.SatisfiesSubquadraticMinimalIndex`. -/
theorem satisfiesSubquadraticMinimalIndex_alternatingGroup {n : ℕ} (hn : 5 ≤ n) :
    SatisfiesSubquadraticMinimalIndex (alternatingGroup (Fin n)) :=
  minimalProperIndex_alternatingGroup_sq_lt_card hn

/-- No prime-cyclic group `Multiplicative (ZMod p)` (`p` prime) satisfies
`Group.SatisfiesSubquadraticMinimalIndex`, since `minimalProperIndex = p` and `p ^ 2 ≥ p`. -/
theorem not_satisfiesSubquadraticMinimalIndex_multiplicative_zmod (p : ℕ) [Fact p.Prime] :
    ¬ SatisfiesSubquadraticMinimalIndex (Multiplicative (ZMod p)) := by
  have hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have _ : Nontrivial (Multiplicative (ZMod p)) :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcard]; exact hp.one_lt)
  obtain ⟨K, hlt, hidx⟩ := exists_lt_top_index_eq_minimalProperIndex (Multiplicative (ZMod p))
  have hdvd : K.index ∣ p := by
    have hd := Subgroup.index_dvd_card K
    rwa [hcard] at hd
  have hne1 : K.index ≠ 1 := fun h1 ↦ hlt.ne (Subgroup.index_eq_one.mp h1)
  have hq : minimalProperIndex (Multiplicative (ZMod p)) = p :=
    hidx.symm.trans ((hp.eq_one_or_self_of_dvd K.index hdvd).resolve_left hne1)
  rw [satisfiesSubquadraticMinimalIndex_iff, hq, hcard]; nlinarith [hp.two_le]

end SubquadraticMinimalIndex

end Group
