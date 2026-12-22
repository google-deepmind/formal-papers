module

public import PaperLib.LinearAlgebra.SesquilinearForm.OrthomodularSpace
public import PaperLib.LinearAlgebra.Projectivization.Subspace

import PaperLib.LinearAlgebra.Projectivization.FundamentalTheorem
import PaperLib.LinearAlgebra.SesquilinearForm.ProjectiveCoordinatization

/-!
# Orthocomplement Polarity and Birkhoff–von Neumann Hermitian Symmetrization

Given a complete orthomodular AC lattice `L` and a line-preserving bijection
`Φ : Order.Orthoset.AtomOrthoset L ≃ Projectivization Kᵐᵒᵖ H` onto the projective space of a right
`K`-vector space `H` over a division ring `K`, we realize elements of `L` as right `K`-submodules
of `H`, construct the left `K`-submodule of dual annihilators of polarity hyperplanes, prove that
polarity induces a collineation onto its projectivization, and (for `3 ≤ Module.rank Kᵐᵒᵖ H`)
apply the Fundamental Theorem of Projective Geometry and Birkhoff–von Neumann symmetrization to
produce a `StarRing K` structure and an orthomodular `*`-Hermitian form `h` with
`L ≃ₒ⊥ OrthomodularSpace.ClosedSubspace h hom.isAnisotropic`.

## Main definitions

* `PaperLib.OrthomodularSpace.submoduleOfLatticeElem`: right `K`-submodule
  `{0} ∪ {v ≠ 0 | Φ⁻¹([v]) ≤ x}` of `H` associated to `x : L`.
* `PaperLib.OrthomodularSpace.dualAnnihilatorSubmodule`: left `K`-submodule of `H →ₗ[Kᵐᵒᵖ] K`
  spanned by right `K`-linear functionals annihilating polarity hyperplanes `M(Φ⁻¹(q)ᶜ)`.

## Main results

* `PaperLib.OrthomodularSpace.exists_starHermitianForm_of_coordinatization`: when
  `3 ≤ Module.rank Kᵐᵒᵖ H`, constructs a `StarRing K` involution and an orthomodular `*`-Hermitian
  form `h : TauCeti.StarHermitianForm K H` together with an ortholattice isomorphism
  `L ≃ₒ⊥ OrthomodularSpace.ClosedSubspace h hom.isAnisotropic`.
* `PaperLib.OrthomodularSpace.exists_orthomodular_closedSubspace_iso`: every complete,
  product-irreducible, orthomodular AC lattice `L` of height `≥ 4` is ortholattice-isomorphic to
  `OrthomodularSpace.ClosedSubspace h hom.isAnisotropic` for some orthomodular space `(K, H, h)`.

## References

* G. Birkhoff and J. von Neumann, *The logic of quantum mechanics*, Ann. of Math. (2) **37**
  (1936), 823–843. DOI: `10.2307/1968621`.
* E. Artin, *Geometric Algebra*, Interscience Publishers, New York, 1957, Chapter III.
* F. Maeda and S. Maeda, *Theory of Symmetric Lattices*, Grundlehren der mathematischen
  Wissenschaften, vol. 173, Springer-Verlag, Berlin, 1970, Theorem 34.5.
  DOI: `10.1007/978-3-642-46248-1`.
* Bert Lindenhovius, Thomas Vetterlein, *A characterisation of orthomodular spaces by Sasaki
  maps*, arXiv:2207.09148 (2022) (source licensed under CC BY 4.0).
-/

public section

open MulOpposite TauCeti Order Order.Orthoset OrthomodularSpace
open scoped LinearAlgebra.Projectivization Order.Orthoset

namespace PaperLib.OrthomodularSpace

/-! ### Private Semimodularity and Atom-Covering Helpers -/

section LatticeHelpers

section OrthomodularOnly
variable {L : Type*} [CompleteOrthomodularLattice L]

private lemma covBy_compl_of_covBy {u v : L} (h : u ⋖ v) : vᶜ ⋖ uᶜ := by
  refine ⟨lt_of_le_of_ne (Ortholattice.compl_anti h.le)
    (fun heq ↦ h.ne (Ortholattice.compl_inj.mp heq.symm)), fun c hvc hcu ↦ ?_⟩
  have huc : u < cᶜ := lt_of_le_of_ne
    (by simpa only [Ortholattice.compl_compl] using Ortholattice.compl_anti hcu.le)
    (fun heq ↦ hcu.ne
      (by simpa only [Ortholattice.compl_compl] using congrArg Compl.compl heq.symm))
  have hcv : cᶜ < v := lt_of_le_of_ne
    (by simpa only [Ortholattice.compl_compl] using Ortholattice.compl_anti hvc.le)
    (fun heq ↦ hvc.ne
      (by simpa only [Ortholattice.compl_compl] using congrArg Compl.compl heq.symm))
  exact h.2 huc hcv

private lemma isAtom_of_bot_covBy {t : L} (h : (⊥ : L) ⋖ t) : IsAtom t :=
  ⟨h.ne.symm, fun b hbt ↦ by
    by_contra hb0
    exact h.2 (bot_lt_iff_ne_bot.mpr hb0) hbt⟩

private lemma atom_not_le_of_ne {p q : AtomOrthoset L} (hne : p ≠ q) : ¬ p.val ≤ q.val :=
  fun hle ↦ hne (AtomOrthoset.ext ((q.isAtom.le_iff_eq p.isAtom.1).mp hle))

end OrthomodularOnly

section ACLatticeHelpers
variable {L : Type*} [CompleteOrthomodularLattice L] [IsACLattice L]

private lemma exists_atom_le_of_not_le {x y : L} (hnot : ¬ x ≤ y) :
    ∃ a : L, IsAtom a ∧ a ≤ x ∧ ¬ a ≤ y := by
  by_contra hall
  push Not at hall
  exact hnot ((isLUB_atoms_le x).2 fun a ⟨ha, hax⟩ ↦ hall a ha hax)

private lemma covBy_sup_of_inf_covBy_left {x y : L} (h : x ⊓ y ⋖ x) : y ⋖ x ⊔ y := by
  obtain ⟨a, ha, hax, hany⟩ := exists_atom_le_of_not_le (not_le_of_gt h.lt)
  have hay : ¬ a ≤ y := fun hy ↦ hany (le_inf hax hy)
  have hlt : x ⊓ y < (x ⊓ y) ⊔ a :=
    lt_of_le_of_ne le_sup_left (fun heq ↦ hany (heq ▸ le_sup_right))
  have hle : (x ⊓ y) ⊔ a ≤ x := sup_le inf_le_left hax
  have hx_eq : (x ⊓ y) ⊔ a = x :=
    eq_of_le_of_not_lt hle (fun hlt' ↦ h.2 hlt hlt')
  have hsup_eq : y ⊔ a = x ⊔ y := by
    rw [← hx_eq]
    calc
      y ⊔ a = ((x ⊓ y) ⊔ y) ⊔ a := by rw [sup_eq_right.mpr (inf_le_right : x ⊓ y ≤ y)]
      _ = ((x ⊓ y) ⊔ a) ⊔ y := by ac_rfl
  rw [← hsup_eq]
  exact HasCoveringProperty.covBy_sup_of_isAtom_not_le ha hay

private lemma inf_covBy_of_covBy_sup_left {x y : L} (h : x ⋖ x ⊔ y) : x ⊓ y ⋖ y := by
  have hc : xᶜ ⊓ yᶜ ⋖ xᶜ := by
    simpa only [Ortholattice.compl_sup] using covBy_compl_of_covBy h
  have hsup : yᶜ ⋖ (x ⊓ y)ᶜ := by
    simpa only [Ortholattice.compl_inf] using covBy_sup_of_inf_covBy_left hc
  simpa only [Ortholattice.compl_compl] using covBy_compl_of_covBy hsup

private lemma covBy_sup_atoms_of_le {p₁ p₂ r₀ : AtomOrthoset L} (hne : p₁ ≠ p₂)
    (hle : r₀.val ≤ p₁.val ⊔ p₂.val) : r₀.val ⋖ p₁.val ⊔ p₂.val := by
  have hcov1 : p₁.val ⋖ p₁.val ⊔ p₂.val :=
    HasCoveringProperty.covBy_sup_of_isAtom_not_le p₂.isAtom (atom_not_le_of_ne hne.symm)
  by_cases hrp : r₀ = p₁
  · subst hrp; exact hcov1
  · have hcov_r : r₀.val ⋖ r₀.val ⊔ p₁.val :=
      HasCoveringProperty.covBy_sup_of_isAtom_not_le p₁.isAtom (atom_not_le_of_ne (Ne.symm hrp))
    have hlt : p₁.val < r₀.val ⊔ p₁.val :=
      lt_of_le_of_ne le_sup_right (fun heq ↦ atom_not_le_of_ne hrp (heq ▸ le_sup_left))
    have heq : r₀.val ⊔ p₁.val = p₁.val ⊔ p₂.val :=
      eq_of_le_of_not_lt (sup_le hle le_sup_left) (fun hlt' ↦ hcov1.2 hlt hlt')
    rwa [← heq]

end ACLatticeHelpers
end LatticeHelpers

/-! ### Submodule Realization of Lattice Elements and Direct-Sum Decomposition -/

/-- For a line-preserving bijection `Φ : AtomOrthoset L ≃ ℙ Kᵐᵒᵖ H` from the atoms of a complete
orthomodular lattice `L` onto the projective space of a right `K`-vector space `H`, sends each
lattice element `x : L` to the right `K`-submodule `{0} ∪ {v ≠ 0 | Φ⁻¹([v]) ≤ x}` of `H`. -/
def submoduleOfLatticeElem {L K H : Type*} [Order.CompleteOrthomodularLattice L]
    [DivisionRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    (Φ : Order.Orthoset.AtomOrthoset L ≃ Projectivization Kᵐᵒᵖ H)
    (hΦ : ∀ p q r : Order.Orthoset.AtomOrthoset L,
      r.val ≤ p.val ⊔ q.val ↔ Φ r ∈ Projectivization.joinLine (Φ p) (Φ q))
    (x : L) : Submodule Kᵐᵒᵖ H where
  carrier := {v : H | ∀ hv : v ≠ 0, (Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv)).val ≤ x}
  zero_mem' hv := False.elim (hv rfl)
  add_mem' {v w} hv_mem hw_mem := by
    by_cases hv : v = 0
    · subst hv; simpa only [zero_add] using hw_mem
    · by_cases hw : w = 0
      · subst hw; simpa only [add_zero] using hv_mem
      · intro hvw
        let p := Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv)
        let q := Φ.symm (Projectivization.mk Kᵐᵒᵖ w hw)
        let r := Φ.symm (Projectivization.mk Kᵐᵒᵖ (v + w) hvw)
        have hmem : Φ r ∈ Projectivization.joinLine (Φ p) (Φ q) := by
          simp only [p, q, r, Equiv.apply_symm_apply]
          exact (Projectivization.joinLine _ _).mem_add v w hv hw hvw
            (Projectivization.mem_joinLine_left _ _) (Projectivization.mem_joinLine_right _ _)
        exact ((hΦ p q r).mpr hmem).trans (sup_le (hv_mem hv) (hw_mem hw))
  smul_mem' c v hv_mem hcv := by
    have hv : v ≠ 0 := fun h0 ↦ hcv (by rw [h0, smul_zero])
    have hmk : Projectivization.mk Kᵐᵒᵖ (c • v) hcv = Projectivization.mk Kᵐᵒᵖ v hv :=
      (Projectivization.mk_eq_mk_iff' Kᵐᵒᵖ _ _ hcv hv).mpr ⟨c, rfl⟩
    rw [hmk]
    exact hv_mem hv

section SubmoduleRealization
variable {L K H : Type*} [CompleteOrthomodularLattice L]
  [DivisionRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
  (Φ : AtomOrthoset L ≃ ℙ Kᵐᵒᵖ H)
  (hΦ : ∀ p q r : AtomOrthoset L,
    r.val ≤ p.val ⊔ q.val ↔ Φ r ∈ Projectivization.joinLine (Φ p) (Φ q))

private lemma mem_submoduleOfLatticeElem_iff {x : L} {v : H} :
    v ∈ submoduleOfLatticeElem Φ hΦ x ↔
      ∀ hv : v ≠ 0, (Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv)).val ≤ x := Iff.rfl

private lemma pt_submodule_le_submoduleOfLatticeElem_iff (q : ℙ Kᵐᵒᵖ H) (x : L) :
    q.submodule ≤ submoduleOfLatticeElem Φ hΦ x ↔ (Φ.symm q).val ≤ x := by
  induction q using Projectivization.ind with | h v hv =>
  rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
    mem_submoduleOfLatticeElem_iff]
  exact ⟨fun h ↦ h hv, fun h _ ↦ h⟩

private lemma submoduleOfLatticeElem_bot :
    submoduleOfLatticeElem Φ hΦ (⊥ : L) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hv0
  exact (Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv0)).isAtom.1 (le_bot_iff.mp (hv hv0))

private lemma submoduleOfLatticeElem_inf (x y : L) :
    submoduleOfLatticeElem Φ hΦ (x ⊓ y) =
      submoduleOfLatticeElem Φ hΦ x ⊓ submoduleOfLatticeElem Φ hΦ y := by
  ext v
  simp only [Submodule.mem_inf, mem_submoduleOfLatticeElem_iff, le_inf_iff]
  exact ⟨fun h ↦ ⟨fun hv ↦ (h hv).1, fun hv ↦ (h hv).2⟩,
    fun ⟨h₁, h₂⟩ hv ↦ ⟨h₁ hv, h₂ hv⟩⟩

private lemma submoduleOfLatticeElem_atom (p : AtomOrthoset L) :
    submoduleOfLatticeElem Φ hΦ p.val = (Φ p).submodule := by
  refine le_antisymm (fun v hv ↦ ?_) ?_
  · by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · let r := Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv0)
      have hrp : r = p := AtomOrthoset.ext ((p.isAtom.le_iff_eq r.isAtom.1).mp (hv hv0))
      have hmk : Projectivization.mk Kᵐᵒᵖ v hv0 = Φ p := by
        simpa only [r, Equiv.apply_symm_apply] using congrArg Φ hrp
      rw [← hmk, Projectivization.submodule_mk]
      exact Submodule.mem_span_singleton_self v
  · rw [pt_submodule_le_submoduleOfLatticeElem_iff, Equiv.symm_apply_apply]

variable [IsACLattice L]

private lemma submoduleOfLatticeElem_le_iff {x y : L} :
    submoduleOfLatticeElem Φ hΦ x ≤ submoduleOfLatticeElem Φ hΦ y ↔ x ≤ y := by
  refine ⟨fun hle ↦ (isLUB_atoms_le x).2 fun a ⟨ha, hax⟩ ↦ ?_,
    fun hxy v hv hv0 ↦ (hv hv0).trans hxy⟩
  let p : AtomOrthoset L := ⟨a, ha⟩
  have hp : (Φ p).submodule ≤ submoduleOfLatticeElem Φ hΦ y :=
    ((pt_submodule_le_submoduleOfLatticeElem_iff Φ hΦ (Φ p) x).mpr
      (by simpa only [Equiv.symm_apply_apply] using hax)).trans hle
  simpa only [Equiv.symm_apply_apply] using
    (pt_submodule_le_submoduleOfLatticeElem_iff Φ hΦ (Φ p) y).mp hp

private lemma submoduleOfLatticeElem_inj {x y : L} :
    submoduleOfLatticeElem Φ hΦ x = submoduleOfLatticeElem Φ hΦ y ↔ x = y := by
  rw [le_antisymm_iff, submoduleOfLatticeElem_le_iff, submoduleOfLatticeElem_le_iff,
    le_antisymm_iff]

private lemma submoduleOfLatticeElem_sup_atom (x : L) (p : AtomOrthoset L) :
    submoduleOfLatticeElem Φ hΦ (x ⊔ p.val) =
      submoduleOfLatticeElem Φ hΦ x ⊔ submoduleOfLatticeElem Φ hΦ p.val := by
  refine le_antisymm ?_ (sup_le ((submoduleOfLatticeElem_le_iff Φ hΦ).mpr le_sup_left)
    ((submoduleOfLatticeElem_le_iff Φ hΦ).mpr le_sup_right))
  by_cases hpx : p.val ≤ x
  · rw [sup_eq_left.mpr hpx]; exact le_sup_left
  · have hcov_xp : x ⋖ x ⊔ p.val :=
      HasCoveringProperty.covBy_sup_of_isAtom_not_le p.isAtom hpx
    intro v hv
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · let r : AtomOrthoset L := Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv0)
      have hrv : r.val ≤ x ⊔ p.val := hv hv0
      by_cases hrp : r = p
      · have hvp : v ∈ submoduleOfLatticeElem Φ hΦ p.val := by
          rw [submoduleOfLatticeElem_atom, ← hrp]
          simp only [r, Equiv.apply_symm_apply, Projectivization.submodule_mk]
          exact Submodule.mem_span_singleton_self v
        exact Submodule.mem_sup_right hvp
      · by_cases hrx : r.val ≤ x
        · exact Submodule.mem_sup_left (fun _ ↦ hrx)
        · have hxpr_eq : x ⊔ (p.val ⊔ r.val) = x ⊔ p.val := by
            calc
              x ⊔ (p.val ⊔ r.val) = (x ⊔ p.val) ⊔ r.val := by ac_rfl
              _ = x ⊔ p.val := sup_eq_left.mpr hrv
          have hcov_inf : x ⊓ (p.val ⊔ r.val) ⋖ p.val ⊔ r.val :=
            inf_covBy_of_covBy_sup_left (hxpr_eq.symm ▸ hcov_xp)
          have hnot_le_bot : ¬ x ⊓ (p.val ⊔ r.val) ≤ ⊥ := fun hbot ↦ by
            have hcov_bot : (⊥ : L) ⋖ p.val ⊔ r.val := le_bot_iff.mp hbot ▸ hcov_inf
            have hplt : p.val < p.val ⊔ r.val := lt_of_le_of_ne le_sup_left
              (fun heq ↦ atom_not_le_of_ne hrp (heq ▸ le_sup_right))
            exact hcov_bot.2 p.isAtom.bot_lt hplt
          obtain ⟨a, ha, has, _⟩ := exists_atom_le_of_not_le hnot_le_bot
          let s : AtomOrthoset L := ⟨a, ha⟩
          have hsx : s.val ≤ x := has.trans inf_le_left
          have hspr : s.val ≤ p.val ⊔ r.val := has.trans inf_le_right
          have hsp_ne : s ≠ p := fun heq ↦ hpx (heq ▸ hsx)
          have hcov_pr : p.val ⋖ p.val ⊔ r.val :=
            HasCoveringProperty.covBy_sup_of_isAtom_not_le r.isAtom (atom_not_le_of_ne hrp)
          have hplt_ps : p.val < p.val ⊔ s.val := lt_of_le_of_ne le_sup_left
            (fun heq ↦ atom_not_le_of_ne hsp_ne (heq ▸ le_sup_right))
          have hps_eq : p.val ⊔ s.val = p.val ⊔ r.val :=
            eq_of_le_of_not_lt (sup_le le_sup_left hspr) (fun hlt ↦ hcov_pr.2 hplt_ps hlt)
          have hr_mem : Φ r ∈ Projectivization.joinLine (Φ p) (Φ s) :=
            (hΦ p s r).mp (hps_eq ▸ le_sup_right)
          have hv_join : v ∈ (Projectivization.joinLine (Φ p) (Φ s)).submodule := by
            rw [Projectivization.Subspace.mem_submodule_iff _ hv0]
            simpa only [r, Equiv.apply_symm_apply] using hr_mem
          rw [Projectivization.submodule_joinLine, ← submoduleOfLatticeElem_atom Φ hΦ p,
            ← submoduleOfLatticeElem_atom Φ hΦ s, sup_comm] at hv_join
          exact (sup_le_sup ((submoduleOfLatticeElem_le_iff Φ hΦ).mpr hsx) le_rfl) hv_join

private lemma isCompl_submoduleOfLatticeElem_compl (e : L) :
    IsCompl (submoduleOfLatticeElem Φ hΦ e) (submoduleOfLatticeElem Φ hΦ eᶜ) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [← submoduleOfLatticeElem_inf, Ortholattice.inf_compl_eq_bot, submoduleOfLatticeElem_bot]
  · rw [eq_top_iff]
    intro v _
    by_cases hv0 : v = 0
    · subst hv0; exact Submodule.zero_mem _
    · let s : AtomOrthoset L := Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv0)
      have hvs : v ∈ submoduleOfLatticeElem Φ hΦ s.val := fun _ ↦ le_rfl
      by_cases hse : s.val ≤ e
      · exact Submodule.mem_sup_left (((submoduleOfLatticeElem_le_iff Φ hΦ).mpr hse) hvs)
      · have hcov_es : e ⋖ e ⊔ s.val :=
          HasCoveringProperty.covBy_sup_of_isAtom_not_le s.isAtom hse
        let t_val : L := (e ⊔ s.val) ⊓ eᶜ
        have hhus : e ⊔ s.val = e ⊔ t_val :=
          CompleteOrthomodularLattice.orthomodular (le_sup_left : e ≤ e ⊔ s.val)
        have het_bot : e ⊓ t_val = ⊥ := le_bot_iff.mp <|
          (inf_le_inf_left e (inf_le_right : t_val ≤ eᶜ)).trans (Ortholattice.inf_compl_eq_bot e).le
        have ht_atom : IsAtom t_val := isAtom_of_bot_covBy <|
          het_bot ▸ inf_covBy_of_covBy_sup_left (hhus ▸ hcov_es)
        let t : AtomOrthoset L := ⟨t_val, ht_atom⟩
        have hv_et : v ∈ submoduleOfLatticeElem Φ hΦ (e ⊔ t.val) := by
          rw [← hhus]
          exact ((submoduleOfLatticeElem_le_iff Φ hΦ).mpr le_sup_right) hvs
        rw [submoduleOfLatticeElem_sup_atom Φ hΦ e t] at hv_et
        exact (sup_le_sup le_rfl
          ((submoduleOfLatticeElem_le_iff Φ hΦ).mpr (inf_le_right : t.val ≤ eᶜ))) hv_et

private lemma exists_joinLine_annihilator {q₁ q₂ : ℙ Kᵐᵒᵖ H} (hqq : q₁ ≠ q₂)
    {h₁ h₂ : H →ₗ[Kᵐᵒᵖ] K}
    (hh₁ : ∀ w ∈ submoduleOfLatticeElem Φ hΦ (Φ.symm q₁).valᶜ, h₁ w = 0)
    (hh₂ : ∀ w ∈ submoduleOfLatticeElem Φ hΦ (Φ.symm q₂).valᶜ, h₂ w = 0) :
    ∃ q₃ ∈ Projectivization.joinLine q₁ q₂,
      ∀ w ∈ submoduleOfLatticeElem Φ hΦ (Φ.symm q₃).valᶜ, (h₁ + h₂) w = 0 := by
  let p₁ := Φ.symm q₁
  let p₂ := Φ.symm q₂
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ hqq (Φ.symm.injective heq)
  let e : L := p₁.val ⊔ p₂.val
  let g : H →ₗ[Kᵐᵒᵖ] K := h₁ + h₂
  have hg_ec : ∀ w ∈ submoduleOfLatticeElem Φ hΦ eᶜ, g w = 0 := by
    intro w hw
    rw [show eᶜ = p₁.valᶜ ⊓ p₂.valᶜ from Ortholattice.compl_sup p₁.val p₂.val,
      submoduleOfLatticeElem_inf] at hw
    simp [g, hh₁ w hw.1, hh₂ w hw.2]
  have hrep1_mem : q₁.rep ∈ submoduleOfLatticeElem Φ hΦ e :=
    ((pt_submodule_le_submoduleOfLatticeElem_iff Φ hΦ q₁ e).mpr le_sup_left)
      (by rw [q₁.submodule_eq]; exact Submodule.subset_span rfl)
  have hrep2_mem : q₂.rep ∈ submoduleOfLatticeElem Φ hΦ e :=
    ((pt_submodule_le_submoduleOfLatticeElem_iff Φ hΦ q₂ e).mpr le_sup_right)
      (by rw [q₂.submodule_eq]; exact Submodule.subset_span rfl)
  have hex_w₀ : ∃ w₀ : H, w₀ ≠ 0 ∧ w₀ ∈ submoduleOfLatticeElem Φ hΦ e ∧ g w₀ = 0 := by
    by_cases hg1 : g q₁.rep = 0
    · exact ⟨q₁.rep, q₁.rep_ne_zero, hrep1_mem, hg1⟩
    · let c : K := (g q₁.rep)⁻¹ * g q₂.rep
      let w₀ : H := q₂.rep - op c • q₁.rep
      have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hqq <| by
        have hmem : q₂.rep ∈ Kᵐᵒᵖ ∙ q₁.rep :=
          Submodule.mem_span_singleton.mpr ⟨op c, (sub_eq_zero.mp h0).symm⟩
        rw [← q₁.mk_rep, ← q₂.mk_rep]
        exact ((Projectivization.mk_eq_mk_iff_mem_span
          q₂.rep_ne_zero q₁.rep_ne_zero).mpr hmem).symm
      exact ⟨w₀, hw₀_ne,
        Submodule.sub_mem _ hrep2_mem (Submodule.smul_mem _ _ hrep1_mem), by
          simp only [w₀, c, map_sub, map_smul, MulOpposite.smul_eq_mul_unop, unop_op]
          rw [← mul_assoc, mul_inv_cancel₀ hg1, one_mul, sub_self]⟩
  obtain ⟨w₀, hw₀_ne, hw₀_e, hgw₀⟩ := hex_w₀
  let r₀ : AtomOrthoset L := Φ.symm (Projectivization.mk Kᵐᵒᵖ w₀ hw₀_ne)
  have hr₀_cov : r₀.val ⋖ e := covBy_sup_atoms_of_le hp_ne (hw₀_e hw₀_ne)
  let r_val : L := e ⊓ r₀.valᶜ
  have hhus : e = r₀.val ⊔ r_val := CompleteOrthomodularLattice.orthomodular (hw₀_e hw₀_ne)
  have hbot_r : r₀.val ⊓ r_val = ⊥ := le_bot_iff.mp <|
    (inf_le_inf_left r₀.val (inf_le_right : r_val ≤ r₀.valᶜ)).trans
      (Ortholattice.inf_compl_eq_bot r₀.val).le
  have hr_atom : IsAtom r_val := isAtom_of_bot_covBy <|
    hbot_r ▸ inf_covBy_of_covBy_sup_left (hhus ▸ hr₀_cov)
  let r : AtomOrthoset L := ⟨r_val, hr_atom⟩
  have hr_join : Φ r ∈ Projectivization.joinLine q₁ q₂ := by
    simpa only [p₁, p₂, Equiv.apply_symm_apply] using (hΦ p₁ p₂ r).mp (inf_le_left : r.val ≤ e)
  refine ⟨Φ r, hr_join, fun w hw ↦ ?_⟩
  rw [Equiv.symm_apply_apply,
    show r.valᶜ = eᶜ ⊔ r₀.val by
      simp only [r, r_val, Ortholattice.compl_inf, Ortholattice.compl_compl],
    submoduleOfLatticeElem_sup_atom Φ hΦ eᶜ r₀,
    submoduleOfLatticeElem_atom Φ hΦ r₀] at hw
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hw
  have hmr₀ : (Φ r₀).submodule = Kᵐᵒᵖ ∙ w₀ := by
    simp only [r₀, Equiv.apply_symm_apply, Projectivization.submodule_mk]
  rw [hmr₀, Submodule.mem_span_singleton] at hu₂
  obtain ⟨a, rfl⟩ := hu₂
  rw [map_add, hg_ec u₁ hu₁, zero_add, map_smul, hgw₀, smul_zero]

end SubmoduleRealization

/-! ### Dual Annihilator Submodule and Polarity Collineation -/

/-- The left `K`-submodule of the algebraic dual `H →ₗ[Kᵐᵒᵖ] K` consisting of `0` together with all
right `K`-linear functionals annihilating a polarity hyperplane `M(Φ⁻¹(q)ᶜ)` (`q : ℙ Kᵐᵒᵖ H`). -/
def dualAnnihilatorSubmodule {L K H : Type*} [Order.CompleteOrthomodularLattice L]
    [Order.IsACLattice L] [DivisionRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    (Φ : Order.Orthoset.AtomOrthoset L ≃ Projectivization Kᵐᵒᵖ H)
    (hΦ : ∀ p q r : Order.Orthoset.AtomOrthoset L,
      r.val ≤ p.val ⊔ q.val ↔ Φ r ∈ Projectivization.joinLine (Φ p) (Φ q)) :
    Submodule K (H →ₗ[Kᵐᵒᵖ] K) where
  carrier := {f : H →ₗ[Kᵐᵒᵖ] K | f = 0 ∨
    ∃ q : ℙ Kᵐᵒᵖ H, ∀ w ∈ submoduleOfLatticeElem Φ hΦ (Φ.symm q).valᶜ, f w = 0}
  zero_mem' := Or.inl rfl
  smul_mem' a f hf := by
    rcases hf with rfl | ⟨q, hq⟩
    · exact Or.inl (smul_zero a)
    · exact Or.inr ⟨q, fun w hw ↦ by simp [hq w hw]⟩
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    rcases hf₁ with rfl | ⟨q₁, hq₁⟩
    · rw [zero_add]; exact hf₂
    · rcases hf₂ with rfl | ⟨q₂, hq₂⟩
      · rw [add_zero]; exact Or.inr ⟨q₁, hq₁⟩
      · by_cases hqq : q₁ = q₂
        · subst hqq
          exact Or.inr ⟨q₁, fun w hw ↦ by simp [hq₁ w hw, hq₂ w hw]⟩
        · obtain ⟨q₃, _, hq₃⟩ := exists_joinLine_annihilator Φ hΦ hqq hq₁ hq₂
          exact Or.inr ⟨q₃, hq₃⟩

section PolarityCollineation
variable {L K H : Type*} [CompleteOrthomodularLattice L] [IsACLattice L]
  [DivisionRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
  (Φ : AtomOrthoset L ≃ ℙ Kᵐᵒᵖ H)
  (hΦ : ∀ p q r : AtomOrthoset L,
    r.val ≤ p.val ⊔ q.val ↔ Φ r ∈ Projectivization.joinLine (Φ p) (Φ q))

private def polarityHyperplane (q : ℙ Kᵐᵒᵖ H) : Submodule Kᵐᵒᵖ H :=
  submoduleOfLatticeElem Φ hΦ (Φ.symm q).valᶜ

private lemma isCompl_pt_polarityHyperplane (q : ℙ Kᵐᵒᵖ H) :
    IsCompl q.submodule (polarityHyperplane Φ hΦ q) := by
  have hq : q.submodule = submoduleOfLatticeElem Φ hΦ (Φ.symm q).val := by
    simpa only [Equiv.apply_symm_apply] using (submoduleOfLatticeElem_atom Φ hΦ (Φ.symm q)).symm
  rw [hq]
  exact isCompl_submoduleOfLatticeElem_compl Φ hΦ (Φ.symm q).val

private noncomputable def polarityProj (q : ℙ Kᵐᵒᵖ H) : H →ₗ[Kᵐᵒᵖ] H :=
  q.submodule.projection (polarityHyperplane Φ hΦ q) (isCompl_pt_polarityHyperplane Φ hΦ q)

private lemma polarityProj_mem (q : ℙ Kᵐᵒᵖ H) (v : H) :
    polarityProj Φ hΦ q v ∈ q.submodule :=
  q.submodule.projection_apply_mem (isCompl_pt_polarityHyperplane Φ hΦ q) v

private noncomputable def coordScalar (q : ℙ Kᵐᵒᵖ H) (u : H) (hu : u ∈ q.submodule) : K := by
  classical
  exact ((Submodule.mem_span_singleton.mp (q.submodule_eq ▸ hu)).choose).unop

private lemma op_coordScalar_smul (q : ℙ Kᵐᵒᵖ H) (u : H) (hu : u ∈ q.submodule) :
    op (coordScalar q u hu) • q.rep = u := by
  classical
  simpa only [coordScalar, op_unop] using
    (Submodule.mem_span_singleton.mp (q.submodule_eq ▸ hu)).choose_spec

private lemma coordScalar_unique (q : ℙ Kᵐᵒᵖ H) (u : H) (hu : u ∈ q.submodule) {a : K}
    (ha : op a • q.rep = u) : coordScalar q u hu = a := by
  have hdiff : op (coordScalar q u hu - a) • q.rep = 0 := by
    rw [op_sub, sub_smul, op_coordScalar_smul q u hu, ha, sub_self]
  exact sub_eq_zero.mp <| congrArg MulOpposite.unop <|
    (smul_eq_zero.mp hdiff).resolve_right q.rep_ne_zero

private noncomputable def canonicalFunctional (q : ℙ Kᵐᵒᵖ H) : H →ₗ[Kᵐᵒᵖ] K where
  toFun v := coordScalar q (polarityProj Φ hΦ q v) (polarityProj_mem Φ hΦ q v)
  map_add' v₁ v₂ := coordScalar_unique q _ (polarityProj_mem Φ hΦ q (v₁ + v₂)) <| by
    rw [op_add, add_smul, op_coordScalar_smul, op_coordScalar_smul, ← map_add]
  map_smul' c v := coordScalar_unique q _ (polarityProj_mem Φ hΦ q (c • v)) <| by
    rw [RingHom.id_apply, MulOpposite.smul_eq_mul_unop, op_mul, op_unop, mul_smul,
      op_coordScalar_smul, ← map_smul]

private lemma canonicalFunctional_rep (q : ℙ Kᵐᵒᵖ H) :
    canonicalFunctional Φ hΦ q q.rep = 1 :=
  coordScalar_unique q _ (polarityProj_mem Φ hΦ q q.rep) <| by
    rw [op_one, one_smul]
    exact (q.submodule.projection_apply_of_mem_left (isCompl_pt_polarityHyperplane Φ hΦ q)
      (by rw [q.submodule_eq]; exact Submodule.subset_span rfl)).symm

private lemma canonicalFunctional_ne_zero (q : ℙ Kᵐᵒᵖ H) :
    canonicalFunctional Φ hΦ q ≠ 0 := fun h0 ↦
  one_ne_zero ((canonicalFunctional_rep Φ hΦ q).symm.trans (by simp [h0]))

private lemma canonicalFunctional_eq_zero_of_mem (q : ℙ Kᵐᵒᵖ H) {w : H}
    (hw : w ∈ polarityHyperplane Φ hΦ q) : canonicalFunctional Φ hΦ q w = 0 :=
  coordScalar_unique q _ (polarityProj_mem Φ hΦ q w) <| by
    rw [op_zero, zero_smul]
    exact (q.submodule.projection_apply_of_mem_right (isCompl_pt_polarityHyperplane Φ hΦ q) hw).symm

private lemma sub_canonicalFunctional_smul_mem (q : ℙ Kᵐᵒᵖ H) (v : H) :
    v - op (canonicalFunctional Φ hΦ q v) • q.rep ∈ polarityHyperplane Φ hΦ q := by
  let hc := isCompl_pt_polarityHyperplane Φ hΦ q
  have hπ : op (canonicalFunctional Φ hΦ q v) • q.rep = polarityProj Φ hΦ q v :=
    op_coordScalar_smul q (polarityProj Φ hΦ q v) (polarityProj_mem Φ hΦ q v)
  rw [hπ, polarityProj, show v - q.submodule.projection (polarityHyperplane Φ hΦ q) hc v =
    (polarityHyperplane Φ hΦ q).projection q.submodule hc.symm v from
      sub_eq_of_eq_add (Submodule.projection_add_projection_eq_self hc.symm v).symm]
  exact (polarityHyperplane Φ hΦ q).projection_apply_mem hc.symm v

private lemma canonicalFunctional_eq_zero_iff (q : ℙ Kᵐᵒᵖ H) {v : H} :
    canonicalFunctional Φ hΦ q v = 0 ↔ v ∈ polarityHyperplane Φ hΦ q := by
  refine ⟨fun h0 ↦ ?_, canonicalFunctional_eq_zero_of_mem Φ hΦ q⟩
  have hm := sub_canonicalFunctional_smul_mem Φ hΦ q v
  rwa [h0, op_zero, zero_smul, sub_zero] at hm

private lemma eq_smul_canonicalFunctional_of_annihilates (q : ℙ Kᵐᵒᵖ H)
    {f : H →ₗ[Kᵐᵒᵖ] K} (hf : ∀ w ∈ polarityHyperplane Φ hΦ q, f w = 0) :
    f = f q.rep • canonicalFunctional Φ hΦ q := by
  ext v
  have hm := hf _ (sub_canonicalFunctional_smul_mem Φ hΦ q v)
  rw [map_sub, map_smul, MulOpposite.smul_eq_mul_unop, unop_op, sub_eq_zero] at hm
  simpa only [LinearMap.smul_apply, smul_eq_mul] using hm

private lemma canonicalFunctional_mem_dualAnnihilator (q : ℙ Kᵐᵒᵖ H) :
    canonicalFunctional Φ hΦ q ∈ dualAnnihilatorSubmodule Φ hΦ :=
  Or.inr ⟨q, fun _ hw ↦ canonicalFunctional_eq_zero_of_mem Φ hΦ q hw⟩

private noncomputable def dualPointElem (q : ℙ Kᵐᵒᵖ H) : dualAnnihilatorSubmodule Φ hΦ :=
  ⟨canonicalFunctional Φ hΦ q, canonicalFunctional_mem_dualAnnihilator Φ hΦ q⟩

private lemma dualPointElem_ne_zero (q : ℙ Kᵐᵒᵖ H) : dualPointElem Φ hΦ q ≠ 0 :=
  fun h0 ↦ canonicalFunctional_ne_zero Φ hΦ q (congrArg Subtype.val h0)

private noncomputable def polarityEquiv :
    ℙ Kᵐᵒᵖ H ≃ ℙ K (dualAnnihilatorSubmodule Φ hΦ) :=
  Equiv.ofBijective
    (fun q ↦ Projectivization.mk K (dualPointElem Φ hΦ q) (dualPointElem_ne_zero Φ hΦ q))
    ⟨fun q₁ q₂ heq ↦ by
      obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' K _ _
        (dualPointElem_ne_zero Φ hΦ q₁) (dualPointElem_ne_zero Φ hΦ q₂)).mp heq
      have ha0 : a ≠ 0 := fun h0 ↦ dualPointElem_ne_zero Φ hΦ q₁ (by rw [← ha, h0, zero_smul])
      have hH : polarityHyperplane Φ hΦ q₁ = polarityHyperplane Φ hΦ q₂ := by
        ext v
        rw [← canonicalFunctional_eq_zero_iff, ← canonicalFunctional_eq_zero_iff]
        have hv : canonicalFunctional Φ hΦ q₁ v = a * canonicalFunctional Φ hΦ q₂ v :=
          LinearMap.congr_fun (congrArg Subtype.val ha.symm) v
        rw [hv, mul_eq_zero]
        exact ⟨fun h ↦ h.resolve_left ha0, fun h ↦ Or.inr h⟩
      have hval := Ortholattice.compl_inj.mp ((submoduleOfLatticeElem_inj Φ hΦ).mp hH)
      exact Φ.symm.injective (AtomOrthoset.ext hval),
     fun P ↦ by
      induction P using Projectivization.ind with | h g hg =>
      have hg1_ne : g.val ≠ 0 := fun h0 ↦ hg (Subtype.ext h0)
      rcases g.property with hg0 | ⟨q, hq⟩
      · exact False.elim (hg1_ne hg0)
      · refine ⟨q, (Projectivization.mk_eq_mk_iff' K _ _
          (dualPointElem_ne_zero Φ hΦ q) hg).mpr ?_⟩
        let c : K := g.val q.rep
        have hfg : g.val = c • canonicalFunctional Φ hΦ q :=
          eq_smul_canonicalFunctional_of_annihilates Φ hΦ q hq
        have hc0 : c ≠ 0 := fun h0 ↦ hg1_ne (by rw [hfg, h0, zero_smul])
        refine ⟨c⁻¹, Subtype.ext ?_⟩
        change c⁻¹ • g.val = canonicalFunctional Φ hΦ q
        rw [hfg, inv_smul_smul₀ hc0]⟩

private lemma polarityEquiv_apply (q : ℙ Kᵐᵒᵖ H) :
    polarityEquiv Φ hΦ q =
      Projectivization.mk K (dualPointElem Φ hΦ q) (dualPointElem_ne_zero Φ hΦ q) := rfl

private lemma isCollineation_polarityEquiv :
    Projectivization.IsCollineation (polarityEquiv Φ hΦ) := fun q₁ q₂ q₃ ↦ by
  by_cases hqq : q₁ = q₂
  · subst hqq
    rw [Projectivization.mem_joinLine_self_iff, Projectivization.mem_joinLine_self_iff]
    exact (polarityEquiv Φ hΦ).injective.eq_iff.symm
  · refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · let p₁ := Φ.symm q₁
      let p₂ := Φ.symm q₂
      let p₃ := Φ.symm q₃
      let e : L := p₁.val ⊔ p₂.val
      have hp₃_le : p₃.val ≤ e := (hΦ p₁ p₂ p₃).mpr (by simpa [p₁, p₂, p₃] using hmem)
      have hec_le : submoduleOfLatticeElem Φ hΦ eᶜ ≤ polarityHyperplane Φ hΦ q₃ :=
        (submoduleOfLatticeElem_le_iff Φ hΦ).mpr (Ortholattice.compl_anti hp₃_le)
      let f₁ := canonicalFunctional Φ hΦ q₁
      let f₂ := canonicalFunctional Φ hΦ q₂
      let f₃ := canonicalFunctional Φ hΦ q₃
      let β : K := f₁ q₂.rep
      let u : H := q₂.rep - op β • q₁.rep
      have hu_ne : u ≠ 0 := fun h0 ↦ hqq <| by
        have hm : q₂.rep ∈ Kᵐᵒᵖ ∙ q₁.rep :=
          Submodule.mem_span_singleton.mpr ⟨op β, (sub_eq_zero.mp h0).symm⟩
        rw [← q₁.mk_rep, ← q₂.mk_rep]
        exact ((Projectivization.mk_eq_mk_iff_mem_span
          q₂.rep_ne_zero q₁.rep_ne_zero).mpr hm).symm
      have hu_e : u ∈ submoduleOfLatticeElem Φ hΦ e :=
        Submodule.sub_mem _
          (((pt_submodule_le_submoduleOfLatticeElem_iff Φ hΦ q₂ e).mpr le_sup_right)
            (by rw [q₂.submodule_eq]; exact Submodule.subset_span rfl))
          (Submodule.smul_mem _ _
            (((pt_submodule_le_submoduleOfLatticeElem_iff Φ hΦ q₁ e).mpr le_sup_left)
              (by rw [q₁.submodule_eq]; exact Submodule.subset_span rfl)))
      have hf₁u : f₁ u = 0 := by
        simp [u, β, f₁, MulOpposite.smul_eq_mul_unop, canonicalFunctional_rep]
      have hf₂u_ne : f₂ u ≠ 0 := fun hf₂u ↦ hu_ne <| by
        have hu_ec : u ∈ submoduleOfLatticeElem Φ hΦ eᶜ := by
          rw [show eᶜ = p₁.valᶜ ⊓ p₂.valᶜ from Ortholattice.compl_sup p₁.val p₂.val,
            submoduleOfLatticeElem_inf]
          exact ⟨(canonicalFunctional_eq_zero_iff Φ hΦ q₁).mp hf₁u,
            (canonicalFunctional_eq_zero_iff Φ hΦ q₂).mp hf₂u⟩
        have hbot : u ∈ (⊥ : Submodule Kᵐᵒᵖ H) :=
          (isCompl_submoduleOfLatticeElem_compl Φ hΦ e).inf_eq_bot ▸ ⟨hu_e, hu_ec⟩
        exact (Submodule.mem_bot Kᵐᵒᵖ).mp hbot
      let c₂ : K := f₃ u * (f₂ u)⁻¹
      let c₁ : K := f₃ q₁.rep - c₂ * f₂ q₁.rep
      have hf_eq : f₃ = c₁ • f₁ + c₂ • f₂ := by
        rw [← sub_eq_zero]
        let δ : H →ₗ[Kᵐᵒᵖ] K := f₃ - (c₁ • f₁ + c₂ • f₂)
        have hδ_q₁ : δ q₁.rep = 0 := by
          simp [δ, c₁, f₁, canonicalFunctional_rep, sub_add_eq_sub_sub]
        have hδ_u : δ u = 0 := by
          simp only [δ, c₂, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, hf₁u, mul_zero, zero_add]
          rw [mul_assoc, inv_mul_cancel₀ hf₂u_ne, mul_one, sub_self]
        have hδ_q₂ : δ q₂.rep = 0 := by
          have hq₂ : q₂.rep = u + op β • q₁.rep := by simp [u]
          rw [hq₂, map_add, map_smul, hδ_u, hδ_q₁, smul_zero, add_zero]
        have hδ_e : ∀ w ∈ submoduleOfLatticeElem Φ hΦ e, δ w = 0 := by
          rw [submoduleOfLatticeElem_sup_atom Φ hΦ p₁.val p₂, submoduleOfLatticeElem_atom,
            submoduleOfLatticeElem_atom]
          simp only [p₁, p₂, Equiv.apply_symm_apply, q₁.submodule_eq, q₂.submodule_eq]
          intro w hw
          obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.mp hw
          obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
          obtain ⟨a₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
          rw [map_add, map_smul, map_smul, hδ_q₁, hδ_q₂, smul_zero, smul_zero, add_zero]
        have hδ_ec : ∀ w ∈ submoduleOfLatticeElem Φ hΦ eᶜ, δ w = 0 := by
          intro w hw
          have hw' := hw
          rw [show eᶜ = p₁.valᶜ ⊓ p₂.valᶜ from Ortholattice.compl_sup p₁.val p₂.val,
            submoduleOfLatticeElem_inf] at hw'
          simp [δ, f₁, f₂, f₃, canonicalFunctional_eq_zero_of_mem Φ hΦ q₃ (hec_le hw),
            canonicalFunctional_eq_zero_of_mem Φ hΦ q₁ hw'.1,
            canonicalFunctional_eq_zero_of_mem Φ hΦ q₂ hw'.2]
        ext v
        have hv_top : v ∈ submoduleOfLatticeElem Φ hΦ e ⊔ submoduleOfLatticeElem Φ hΦ eᶜ :=
          (isCompl_submoduleOfLatticeElem_compl Φ hΦ e).sup_eq_top.symm ▸ Submodule.mem_top
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hv_top
        rw [map_add, hδ_e v₁ hv₁, hδ_ec v₂ hv₂, add_zero, LinearMap.zero_apply]
      rw [Projectivization.mem_joinLine_iff_submodule_le, polarityEquiv_apply, polarityEquiv_apply,
        polarityEquiv_apply, Projectivization.submodule_mk, Projectivization.submodule_mk,
        Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_sup.mpr ⟨c₁ • dualPointElem Φ hΦ q₁,
        Submodule.smul_mem _ c₁ (Submodule.mem_span_singleton_self _),
        c₂ • dualPointElem Φ hΦ q₂,
        Submodule.smul_mem _ c₂ (Submodule.mem_span_singleton_self _), Subtype.ext hf_eq.symm⟩
    · rw [Projectivization.mem_joinLine_iff_submodule_le, polarityEquiv_apply, polarityEquiv_apply,
        polarityEquiv_apply, Projectivization.submodule_mk, Projectivization.submodule_mk,
        Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hmem
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨a₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
      obtain ⟨a₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
      have hf_sum : a₁ • canonicalFunctional Φ hΦ q₁ + a₂ • canonicalFunctional Φ hΦ q₂ =
          canonicalFunctional Φ hΦ q₃ := congrArg Subtype.val hu_sum
      obtain ⟨q₄, hq₄_join, hq₄_ann⟩ := exists_joinLine_annihilator Φ hΦ hqq
        (h₁ := a₁ • canonicalFunctional Φ hΦ q₁) (h₂ := a₂ • canonicalFunctional Φ hΦ q₂)
        (fun w hw ↦ by
          rw [LinearMap.smul_apply, canonicalFunctional_eq_zero_of_mem Φ hΦ q₁ hw, smul_zero])
        (fun w hw ↦ by
          rw [LinearMap.smul_apply, canonicalFunctional_eq_zero_of_mem Φ hΦ q₂ hw, smul_zero])
      rw [hf_sum] at hq₄_ann
      let c : K := canonicalFunctional Φ hΦ q₃ q₄.rep
      have hfg : canonicalFunctional Φ hΦ q₃ = c • canonicalFunctional Φ hΦ q₄ :=
        eq_smul_canonicalFunctional_of_annihilates Φ hΦ q₄ hq₄_ann
      have hpt_eq : polarityEquiv Φ hΦ q₃ = polarityEquiv Φ hΦ q₄ :=
        (Projectivization.mk_eq_mk_iff' K _ _
          (dualPointElem_ne_zero Φ hΦ q₃) (dualPointElem_ne_zero Φ hΦ q₄)).mpr
          ⟨c, Subtype.ext hfg.symm⟩
      exact (polarityEquiv Φ hΦ).injective hpt_eq ▸ hq₄_join

end PolarityCollineation

/-! ### Birkhoff–von Neumann Symmetrization and Closed-Subspace Representation -/

/-- **Birkhoff–von Neumann Symmetrization & Orthomodular Representation from Coordinatization**:
given a complete orthomodular AC lattice `L` and a line-preserving bijection
`Φ : AtomOrthoset L ≃ ℙ Kᵐᵒᵖ H` onto the projective space of a right `K`-vector space `H` of
dimension `3 ≤ Module.rank Kᵐᵒᵖ H`, there exist an involutorial anti-automorphism `StarRing K` and
an orthomodular `*`-Hermitian form `h : TauCeti.StarHermitianForm K H` such that `L` is
ortholattice-isomorphic to `OrthomodularSpace.ClosedSubspace h hom.isAnisotropic`. -/
theorem exists_starHermitianForm_of_coordinatization.{u} {L K H : Type u}
    [Order.CompleteOrthomodularLattice L] [Order.IsACLattice L]
    [DivisionRing K] [AddCommGroup H] [Module Kᵐᵒᵖ H]
    (hrank : 3 ≤ Module.rank Kᵐᵒᵖ H)
    (Φ : Order.Orthoset.AtomOrthoset L ≃ Projectivization Kᵐᵒᵖ H)
    (hΦ : ∀ p q r : Order.Orthoset.AtomOrthoset L,
      r.val ≤ p.val ⊔ q.val ↔ Φ r ∈ Projectivization.joinLine (Φ p) (Φ q)) :
    ∃ (_ : StarRing K) (h : TauCeti.StarHermitianForm K H)
      (hom : OrthomodularSpace.IsOrthomodular h),
      Nonempty (L ≃ₒ⊥ OrthomodularSpace.ClosedSubspace h hom.isAnisotropic) := by
  obtain ⟨σ, σ', hσσ', hσ'σ, E, hψE⟩ :=
    Projectivization.exists_semilinearEquiv_of_isCollineation
      (isCollineation_polarityEquiv Φ hΦ) hrank
  let _ : RingHomInvPair σ σ' := hσσ'
  let _ : RingHomInvPair σ' σ := hσ'σ
  have hE : ∀ q : ℙ Kᵐᵒᵖ H, (polarityEquiv Φ hΦ q).submodule = q.submodule.map E.toLinearMap :=
    fun q ↦ by rw [hψE, Projectivization.submodule_semilinearMapEquiv]
  let τ : K ≃+* Kᵐᵒᵖ :=
    { toFun := fun a ↦ op (σ (op a))
      invFun := fun b ↦ (σ' b.unop).unop
      left_inv := fun a ↦ by
        change (σ' (op (σ (op a))).unop).unop = a
        rw [unop_op, hσ'σ.comp_apply_eq₂, unop_op]
      right_inv := fun b ↦ by
        change op (σ (op (σ' b.unop).unop)) = b
        rw [op_unop, hσσ'.comp_apply_eq₂, op_unop]
      map_mul' := fun a b ↦ by rw [op_mul, map_mul, ← op_mul]
      map_add' := fun a b ↦ by rw [op_add, map_add, op_add] }
  let B : H → H → K := fun u v ↦ (E u).val v
  have hB_add_left : ∀ u₁ u₂ v : H, B (u₁ + u₂) v = B u₁ v + B u₂ v := fun u₁ u₂ v ↦ by
    change (E (u₁ + u₂)).val v = (E u₁).val v + (E u₂).val v
    rw [map_add]; rfl
  have hB_add_right : ∀ u v₁ v₂ : H, B u (v₁ + v₂) = B u v₁ + B u v₂ := fun u v₁ v₂ ↦
    map_add (E u).val v₁ v₂
  have hB_zero_left : ∀ v : H, B 0 v = 0 := fun v ↦ by
    change (E 0).val v = 0; rw [map_zero]; rfl
  have hB_zero_right : ∀ u : H, B u 0 = 0 := fun u ↦ map_zero (E u).val
  have hB_smul_right : ∀ (u v : H) (a : K), B u (op a • v) = B u v * a := fun u v a ↦ by
    change (E u).val (op a • v) = (E u).val v * a
    rw [map_smul, MulOpposite.smul_eq_mul_unop, unop_op]
  have hB_smul_left : ∀ (u v : H) (a : K), B (op a • u) v = (τ a).unop * B u v := fun u v a ↦ by
    change (E (op a • u)).val v = σ (op a) * (E u).val v
    rw [map_smulₛₗ]; rfl
  have hEu_scale : ∀ {u : H} (hu : u ≠ 0),
      ∃ a : K, a ≠ 0 ∧
        (E u).val = a • canonicalFunctional Φ hΦ (Projectivization.mk Kᵐᵒᵖ u hu) := by
    intro u hu
    let q := Projectivization.mk Kᵐᵒᵖ u hu
    have hmem : E u ∈ (polarityEquiv Φ hΦ q).submodule := by
      rw [hE q, Projectivization.submodule_mk]
      exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self u)
    rw [polarityEquiv_apply, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hEu_ne : E u ≠ 0 := fun h0 ↦ hu (E.injective (h0.trans (map_zero E).symm))
    have ha0 : a ≠ 0 := fun h0 ↦ hEu_ne (by rw [← ha, h0, zero_smul])
    exact ⟨a, ha0, congrArg Subtype.val ha.symm⟩
  have hB_zero_iff_mem : ∀ {u : H} (hu : u ≠ 0) (v : H),
      B u v = 0 ↔ v ∈ polarityHyperplane Φ hΦ (Projectivization.mk Kᵐᵒᵖ u hu) := by
    intro u hu v
    obtain ⟨a, ha0, hEu⟩ := hEu_scale hu
    change (E u).val v = 0 ↔ _
    rw [hEu, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, ← canonicalFunctional_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_left ha0, fun h ↦ Or.inr h⟩
  have hB_perp_iff : ∀ {u v : H} (hu : u ≠ 0) (hv : v ≠ 0),
      B u v = 0 ↔
        Φ.symm (Projectivization.mk Kᵐᵒᵖ v hv) ⊥ₒ Φ.symm (Projectivization.mk Kᵐᵒᵖ u hu) := by
    intro u v hu hv
    rw [hB_zero_iff_mem hu v, polarityHyperplane, mem_submoduleOfLatticeElem_iff]
    exact ⟨fun h ↦ h hv, fun h _ ↦ h⟩
  have hB_comm : ∀ u v : H, B u v = 0 ↔ B v u = 0 := fun u v ↦ by
    by_cases hu : u = 0
    · subst hu; simp [hB_zero_left, hB_zero_right]
    · by_cases hv : v = 0
      · subst hv; simp [hB_zero_left, hB_zero_right]
      · rw [hB_perp_iff hu hv, hB_perp_iff hv hu, Orthoset.perp_comm]
  have hB_aniso : ∀ u : H, B u u = 0 → u = 0 := fun u huu ↦ by
    by_contra hu
    exact Orthoset.not_perp_self _ ((hB_perp_iff hu hu).mp huu)
  have hτ_ne : ∀ {a : K}, a ≠ 0 → (τ a).unop ≠ 0 := fun {a} ha h0 ↦ by
    have hop : τ a = 0 := by rw [← op_unop (τ a), h0, op_zero]
    exact ha (τ.injective (hop.trans (map_zero τ).symm))
  have hex_delta : ∀ {x : H}, x ≠ 0 →
      ∃! d : K, ∀ y : H, B y x = (τ (B x y)).unop * d := by
    intro x hx
    let gx : H →ₗ[Kᵐᵒᵖ] K :=
      { toFun := fun y ↦ τ.symm (op (B y x))
        map_add' := fun y₁ y₂ ↦ by rw [hB_add_left, op_add, map_add]
        map_smul' := fun c y ↦ by
          rw [RingHom.id_apply, ← op_unop c, hB_smul_left, op_mul, op_unop, map_mul,
            τ.symm_apply_apply, MulOpposite.smul_eq_mul_unop, unop_op] }
    have hgx_ann : ∀ w ∈ polarityHyperplane Φ hΦ (Projectivization.mk Kᵐᵒᵖ x hx), gx w = 0 := by
      intro w hw
      have h0 : B w x = 0 := (hB_comm x w).mp ((hB_zero_iff_mem hx w).mpr hw)
      simp [gx, h0]
    obtain ⟨a, ha0, hEx⟩ := hEu_scale hx
    have hgx_eq := eq_smul_canonicalFunctional_of_annihilates Φ hΦ
      (Projectivization.mk Kᵐᵒᵖ x hx) hgx_ann
    let c₀ : K := gx (Projectivization.mk Kᵐᵒᵖ x hx).rep * a⁻¹
    have hgx_Ex : ∀ y : H, τ.symm (op (B y x)) = c₀ * B x y := fun y ↦ by
      have h1 := LinearMap.congr_fun hgx_eq y
      have h2 := LinearMap.congr_fun hEx y
      simp only [LinearMap.smul_apply, smul_eq_mul] at h1 h2
      change gx y = c₀ * (E x).val y
      rw [h1, h2, ← mul_assoc, mul_assoc _ a⁻¹ a, inv_mul_cancel₀ ha0, mul_one]
    let d : K := (τ c₀).unop
    have hd_spec : ∀ y : H, B y x = (τ (B x y)).unop * d := fun y ↦ by
      have happ : τ (τ.symm (op (B y x))) = τ (c₀ * B x y) := congrArg τ (hgx_Ex y)
      rw [τ.apply_symm_apply, map_mul] at happ
      simpa only [d, unop_mul, unop_op] using congrArg MulOpposite.unop happ
    refine ⟨d, hd_spec, fun d' hd' ↦ ?_⟩
    have hxx_ne : B x x ≠ 0 := fun h0 ↦ hx (hB_aniso x h0)
    exact mul_left_cancel₀ (hτ_ne hxx_ne) ((hd' x).symm.trans (hd_spec x))
  let delta : ∀ {x : H}, x ≠ 0 → K := fun {_} hx ↦ (hex_delta hx).choose
  have hdelta_spec : ∀ {x : H} (hx : x ≠ 0) (y : H), B y x = (τ (B x y)).unop * delta hx :=
    fun hx ↦ (hex_delta hx).choose_spec.1
  have hdelta_indep : ∀ {x z : H} (hx : x ≠ 0) (hz : z ≠ 0), z ∉ Kᵐᵒᵖ ∙ x →
      delta hx = delta hz := by
    intro x z hx hz hnot
    have hxz : x + z ≠ 0 := fun h0 ↦ hnot <| by
      rw [eq_neg_of_add_eq_zero_right h0, ← neg_one_smul Kᵐᵒᵖ x]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    have hnot_symm : x ∉ Kᵐᵒᵖ ∙ z := fun hmem ↦ hnot <| by
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have hc0 : c ≠ 0 := fun h0 ↦ hx (by rw [← hc, h0, zero_smul])
      rw [show z = c⁻¹ • x by rw [← hc, inv_smul_smul₀ hc0]]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)
    have hex_sep : ∀ {u w : H} (hu : u ≠ 0) (hw : w ≠ 0), w ∉ Kᵐᵒᵖ ∙ u →
        ∃ y : H, B w y = 0 ∧ B u y ≠ 0 := by
      intro u w hu hw hwu
      have hmk_ne : Projectivization.mk Kᵐᵒᵖ w hw ≠ Projectivization.mk Kᵐᵒᵖ u hu :=
        mt (Projectivization.mk_eq_mk_iff_mem_span hw hu).mp hwu
      have hnot_le : ¬ polarityHyperplane Φ hΦ (Projectivization.mk Kᵐᵒᵖ w hw) ≤
          polarityHyperplane Φ hΦ (Projectivization.mk Kᵐᵒᵖ u hu) := fun hle ↦ hmk_ne <| by
        have hcle := (submoduleOfLatticeElem_le_iff Φ hΦ).mp hle
        have hple := Ortholattice.compl_le_compl_iff.mp hcle
        have hp_eq := AtomOrthoset.ext
          (((Φ.symm _).isAtom.le_iff_eq (Φ.symm _).isAtom.1).mp hple)
        exact Φ.symm.injective hp_eq.symm
      by_contra hall
      push Not at hall
      exact hnot_le fun y hy ↦ (hB_zero_iff_mem hu y).mp (hall y ((hB_zero_iff_mem hw y).mpr hy))
    have hrel : ∀ y : H,
        (τ (B x y)).unop * delta hxz + (τ (B z y)).unop * delta hxz =
          (τ (B x y)).unop * delta hx + (τ (B z y)).unop * delta hz := fun y ↦ by
      have h1 := hdelta_spec hxz y
      rw [hB_add_left, map_add, unop_add, add_mul] at h1
      have h2 : B y (x + z) = (τ (B x y)).unop * delta hx + (τ (B z y)).unop * delta hz := by
        rw [hB_add_right, hdelta_spec hx y, hdelta_spec hz y]
      exact h1.symm.trans h2
    obtain ⟨y₁, hzy₁, hxy₁⟩ := hex_sep hx hz hnot
    have h1 := hrel y₁
    rw [hzy₁, map_zero, unop_zero, zero_mul, zero_mul, add_zero, add_zero] at h1
    have hdx : delta hxz = delta hx := mul_left_cancel₀ (hτ_ne hxy₁) h1
    obtain ⟨y₂, hxy₂, hzy₂⟩ := hex_sep hz hx hnot_symm
    have h2 := hrel y₂
    rw [hxy₂, map_zero, unop_zero, zero_mul, zero_mul, zero_add, zero_add] at h2
    have hdz : delta hxz = delta hz := mul_left_cancel₀ (hτ_ne hzy₂) h2
    exact hdx.symm.trans hdz
  obtain ⟨v_li, hv_li⟩ :=
    Module.le_rank_iff.mp (show ((3 : ℕ) : Cardinal) ≤ Module.rank Kᵐᵒᵖ H from hrank)
  let u₀ : H := v_li 0
  have hu₀ : u₀ ≠ 0 := hv_li.ne_zero 0
  let δ₀ : K := delta hu₀
  have hex_not_mem : ∀ x : H, ∃ w : H, w ∉ Kᵐᵒᵖ ∙ x := fun x ↦ by
    by_contra hall
    push Not at hall
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hall (v_li 0))
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hall (v_li 1))
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hv_li.ne_zero 0 (by rw [← hc₀, h0, zero_smul])
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hv_li.ne_zero 1 (by rw [← hc₁, h0, zero_smul])
    have hlin : c₀⁻¹ • v_li 0 + (-c₁⁻¹) • v_li 1 + (0 : Kᵐᵒᵖ) • v_li 2 = 0 := by
      rw [zero_smul, add_zero, ← hc₀, ← hc₁, inv_smul_smul₀ hc₀_ne, neg_smul,
        inv_smul_smul₀ hc₁_ne, add_neg_cancel]
    have hf := Fintype.linearIndependent_iff.mp hv_li ![c₀⁻¹, -c₁⁻¹, 0]
      (by rw [Fin.sum_univ_three]; exact hlin)
    exact inv_ne_zero hc₀_ne (hf 0)
  have hdelta_const : ∀ {x : H} (hx : x ≠ 0), delta hx = δ₀ := by
    intro x hx
    obtain ⟨w, hwx⟩ := hex_not_mem x
    have hw : w ≠ 0 := by rintro rfl; exact hwx (Submodule.zero_mem _)
    have hdxw : delta hx = delta hw := hdelta_indep hx hw hwx
    by_cases hwu₀ : w ∉ Kᵐᵒᵖ ∙ u₀
    · exact hdxw.trans (hdelta_indep hu₀ hw hwu₀).symm
    · push Not at hwu₀
      obtain ⟨u', hu'u₀⟩ := hex_not_mem u₀
      have hu' : u' ≠ 0 := by rintro rfl; exact hu'u₀ (Submodule.zero_mem _)
      have hu'w : u' ∉ Kᵐᵒᵖ ∙ w := fun hmem ↦
        hu'u₀ (((Submodule.span_singleton_le_iff_mem w _).mpr hwu₀) hmem)
      exact hdxw.trans ((hdelta_indep hw hu' hu'w).trans (hdelta_indep hu₀ hu' hu'u₀).symm)
  have hB_symm_law : ∀ x y : H, B y x = (τ (B x y)).unop * δ₀ := fun x y ↦ by
    by_cases hx : x = 0
    · subst hx; rw [hB_zero_right, hB_zero_left, map_zero, unop_zero, zero_mul]
    · rw [hdelta_spec hx y, hdelta_const hx]
  let c : K := B u₀ u₀
  have hc : c ≠ 0 := fun h0 ↦ hu₀ (hB_aniso u₀ h0)
  have hδ₀_eq : δ₀ = ((τ c).unop)⁻¹ * c :=
    mul_left_cancel₀ (hτ_ne hc)
      (by rw [← mul_assoc, mul_inv_cancel₀ (hτ_ne hc), one_mul, ← hB_symm_law u₀ u₀])
  let starFun : K → K := fun a ↦ c⁻¹ * (τ a).unop * c
  let hFun : H → H → K := fun x y ↦ c⁻¹ * B x y
  have hτ_inv : (τ c⁻¹).unop = ((τ c).unop)⁻¹ := by
    have h1 : (τ c).unop * (τ c⁻¹).unop = 1 := by
      rw [← unop_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, unop_one]
    exact mul_left_cancel₀ (hτ_ne hc) (h1.trans (mul_inv_cancel₀ (hτ_ne hc)).symm)
  have hstar_h : ∀ x y : H, starFun (hFun x y) = hFun y x := fun x y ↦ by
    dsimp only [starFun, hFun]
    rw [map_mul, unop_mul, hτ_inv]
    calc
      c⁻¹ * ((τ (B x y)).unop * ((τ c).unop)⁻¹) * c =
          c⁻¹ * ((τ (B x y)).unop * (((τ c).unop)⁻¹ * c)) := by simp only [mul_assoc]
      _ = c⁻¹ * ((τ (B x y)).unop * δ₀) := by rw [← hδ₀_eq]
      _ = c⁻¹ * B y x := by rw [← hB_symm_law x y]
  have hstar_invol : Function.Involutive starFun := fun a ↦ by
    have h1 : hFun (op a • u₀) u₀ = starFun a := by
      dsimp only [hFun, starFun]
      rw [hB_smul_left, ← mul_assoc]
    rw [← h1, hstar_h]
    dsimp only [hFun]
    rw [hB_smul_right, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  let instStar : StarRing K :=
    { star := starFun
      star_involutive := hstar_invol
      star_mul := fun a b ↦ by
        dsimp only [starFun]
        rw [map_mul, unop_mul]
        calc
          c⁻¹ * ((τ b).unop * (τ a).unop) * c =
              c⁻¹ * (τ b).unop * (c * c⁻¹) * (τ a).unop * c := by
            rw [mul_inv_cancel₀ hc, mul_one]; simp only [mul_assoc]
          _ = (c⁻¹ * (τ b).unop * c) * (c⁻¹ * (τ a).unop * c) := by simp only [mul_assoc]
      star_add := fun a b ↦ by
        dsimp only [starFun]
        rw [map_add, unop_add, mul_add, add_mul] }
  let _ : StarRing K := instStar
  let h : StarHermitianForm K H :=
    { toFun := hFun
      map_add_right' := fun u v₁ v₂ ↦ by dsimp only [hFun]; rw [hB_add_right, mul_add]
      map_op_smul_right' := fun u v a ↦ by dsimp only [hFun]; rw [hB_smul_right, mul_assoc]
      star_apply' := hstar_h }
  have han : IsAnisotropic h := fun x hx0 ↦
    hB_aniso x ((mul_eq_zero.mp hx0).resolve_left (inv_ne_zero hc))
  let e_proj : AtomOrthoset L ≃⊥ₒ Projective h han :=
    { toFun := fun p ↦ ⟨Φ p⟩
      invFun := fun q ↦ Φ.symm q.pt
      left_inv := fun p ↦ Φ.symm_apply_apply p
      right_inv := fun q ↦ by cases q; exact congrArg Projective.ofPt (Φ.apply_symm_apply _)
      map_perp_iff' := fun {p₁ p₂} ↦ by
        rw [Projective.perp_iff_rep]
        change c⁻¹ * B (Φ p₁).rep (Φ p₂).rep = 0 ↔ p₁ ⊥ₒ p₂
        rw [mul_eq_zero, or_iff_right (inv_ne_zero hc),
          hB_perp_iff (Φ p₁).rep_ne_zero (Φ p₂).rep_ne_zero,
          (Φ p₁).mk_rep, (Φ p₂).mk_rep, Φ.symm_apply_apply, Φ.symm_apply_apply,
          Orthoset.perp_comm] }
  let e₀ : L ≃ₒ⊥ ClosedSubspace h han :=
    orthoLatticeIsoOrthoClosedAtomOrthoset.trans
      ((OrthoClosed.congr e_proj).trans (Projective.closedSubspaceOrderIsoOrthoClosed h han).symm)
  have hom : IsOrthomodular h :=
    (ClosedSubspace.completeOrthomodularLattice_iff_isOrthomodular h han).mp
      fun _ _ hMN ↦ OrthoLatticeIso.complOrthomodular_of_orthoLatticeIso e₀.symm hMN
  exact ⟨instStar, h, hom, ⟨e₀⟩⟩

/-- **Maeda–Maeda / Piron closed-subspace representation** (C. Piron 1964; F. Maeda & S. Maeda
1970, Theorems 34.2 & 34.5): every complete, product-irreducible, orthomodular AC lattice `L` in
universe `u` with `4 ≤ Order.height (⊤ : L)` is ortholattice-isomorphic to
`OrthomodularSpace.ClosedSubspace h hom.isAnisotropic` for some orthomodular space `(K, H, h)` over
an associative division `*`-ring `K` in universe `u`. -/
theorem exists_orthomodular_closedSubspace_iso.{u} {L : Type u}
    [Order.CompleteOrthomodularLattice L] [Order.IsACLattice L]
    (hirr : Order.IsProductIrreducible L) (hht : 4 ≤ Order.height (⊤ : L)) :
    ∃ (K H : Type u) (_ : DivisionRing K) (_ : StarRing K)
      (_ : AddCommGroup H) (_ : Module Kᵐᵒᵖ H) (h : TauCeti.StarHermitianForm K H)
      (hom : OrthomodularSpace.IsOrthomodular h),
      Nonempty (L ≃ₒ⊥ OrthomodularSpace.ClosedSubspace h hom.isAnisotropic) := by
  obtain ⟨K, H, instDiv, instAdd, instMod, Φ, hrank4, hΦ⟩ :=
    exists_projective_coordinatization hirr hht
  let _ : DivisionRing K := instDiv
  let _ : AddCommGroup H := instAdd
  let _ : Module Kᵐᵒᵖ H := instMod
  have hrank3 : 3 ≤ Module.rank Kᵐᵒᵖ H := le_trans (by norm_num) hrank4
  obtain ⟨instStar, h, hom, hiso⟩ := exists_starHermitianForm_of_coordinatization hrank3 Φ hΦ
  exact ⟨K, H, instDiv, instStar, instAdd, instMod, h, hom, hiso⟩

end PaperLib.OrthomodularSpace
