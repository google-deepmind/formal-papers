module

public import PaperLib.LinearAlgebra.SymplecticGroup.Card
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.LinearAlgebra.Projectivization.Action

import PaperLib.GroupTheory.Perm.NormalMultipleTransitivity
import PaperLib.GroupTheory.SpecialLinearTwo.Subgroups
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transitivity Bounds for Classical Doubly Transitive Simple Groups

This module proves, under standard Lean axioms, that the two infinite classical Lie-type families
occurring in the Cameron–Praeger classification of finite doubly transitive permutation groups —
$\mathrm{PSL}_m(\mathbb{F}_q)$ on $(q^m - 1)/(q - 1)$ points ($m \ge 2$, $(m, q) \notin \{(2, 2),
(2, 3)\}$) and $\mathrm{Sp}_{2m}(\mathbb{F}_2)$ on $2^{m-1}(2^m \pm 1)$ points ($m \ge 3$) — never
act $4$-pretransitively (and for $m \ge 3$, $\mathrm{PSL}_m(\mathbb{F}_q)$ never acts faithfully and
$3$-pretransitively on $(q^m - 1)/(q - 1)$ points):

1. **Projective special linear groups (`namespace Matrix.ProjectiveSpecialLinearGroup`)**:
   - $2$-pretransitivity of `PSL(ι, F)` on `ℙ F (ι → F)`
     (`isMultiplyPretransitive_two_projectivization`) and failure of $3$-pretransitivity on
     `ℙ F (Fin m → F)` for $m \ge 3$ (`not_isMultiplyPretransitive_three_projectivization`).
   - Non-$4$-pretransitivity of $S \simeq^* \mathrm{PSL}_2(F)$ on degree $|F| + 1$ when
     $4 \le |F|$ (`not_isMultiplyPretransitive_four_fin_two_of_card_eq`), by order comparison.
   - Non-$3$-pretransitivity of any faithful action of $S \simeq^* \mathrm{PSL}_m(F)$ ($m \ge 3$) on
     degree $(|F|^m - 1)/(|F| - 1)$ (`not_isMultiplyPretransitive_three_of_card_eq`), combining the
     unipotent line-stabilizer $p$-subgroup `PSL.iwasawaT` with Burnside fixed-point rigidity.
2. **Symplectic transvections and $\mathrm{Sp}_{2m}(\mathbb{F}_2)$ (`namespace
   Matrix.SymplecticGroup`)**:
   - Ring-polymorphic symplectic transvections `sympTransv v : Matrix.symplecticGroup (Fin m) K`
     with underlying matrix `coe_sympTransv`, action formula `sympTransv_mulVec`, conjugation
     equivariance `conj_sympTransv`, triviality characterization `sympTransv_eq_one_iff`, and
     characteristic-$2$ involution identity `sympTransv_mul_self`.
   - Non-$4$-pretransitivity of any faithful action of $S \simeq^* \mathrm{Sp}_{2m}(\mathbb{F}_2)$
     ($m \ge 3$) on degree $2^{m-1}(2^m \pm 1)$ (`not_isMultiplyPretransitive_four_of_card_eq`),
     via the conjugacy-class size bound $|C| \le 2^{2m} - 1$ for `sympTransv`.

## Main declarations

- `Matrix.ProjectiveSpecialLinearGroup.isMultiplyPretransitive_two_projectivization`,
  `Matrix.ProjectiveSpecialLinearGroup.not_isMultiplyPretransitive_three_projectivization`,
  `Matrix.ProjectiveSpecialLinearGroup.not_isMultiplyPretransitive_four_fin_two_of_card_eq`,
  `Matrix.ProjectiveSpecialLinearGroup.not_isMultiplyPretransitive_three_of_card_eq`.
- `Matrix.SymplecticGroup.sympTransv`, `Matrix.SymplecticGroup.coe_sympTransv`,
  `Matrix.SymplecticGroup.sympTransv_mulVec`, `Matrix.SymplecticGroup.sympTransv_mul_self`,
  `Matrix.SymplecticGroup.conj_sympTransv`, `Matrix.SymplecticGroup.sympTransv_eq_one_iff`,
  `Matrix.SymplecticGroup.not_isMultiplyPretransitive_four_of_card_eq`.
-/

public section

open scoped LinearAlgebra.Projectivization Pointwise

/-! ### Section 1: Projective special linear groups on projective degrees -/

namespace Matrix.ProjectiveSpecialLinearGroup

/-- The canonical action of `Matrix.ProjectiveSpecialLinearGroup ι F` on `ℙ F (ι → F)` is
$2$-pretransitive over every field `F` and finite index type `ι`. -/
theorem isMultiplyPretransitive_two_projectivization
    (ι F : Type*) [Fintype ι] [DecidableEq ι] [Field F] :
    MulAction.IsMultiplyPretransitive
      (Matrix.ProjectiveSpecialLinearGroup ι F) (ℙ F (ι → F)) 2 := by
  let φ : Matrix.SpecialLinearGroup ι F →* Matrix.ProjectiveSpecialLinearGroup ι F :=
    QuotientGroup.mk' _
  let f : ℙ F (ι → F) →ₑ[φ] ℙ F (ι → F) :=
    { toFun := id
      map_smul' := fun g p ↦ (smul_proj_mk g p).symm }
  exact MulAction.IsPretransitive.of_embedding (f := f) Function.surjective_id

private def embFinThreeProj {β : Type*} {x y z : β} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Fin 3 ↪ β where
  toFun i := match i.val with | 0 => x | 1 => y | _ => z
  inj' i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hxy
    · exact absurd hij hxz
    · exact absurd hij.symm hxy
    · rfl
    · exact absurd hij hyz
    · exact absurd hij.symm hxz
    · exact absurd hij.symm hyz
    · rfl

/-- For `3 ≤ m`, the canonical action of `Matrix.ProjectiveSpecialLinearGroup (Fin m) F` on
`ℙ F (Fin m → F)` is not $3$-pretransitive, because collinearity of `[e₀], [e₁], [e₀ + e₁]` is
preserved while `[e₀], [e₁], [e₂]` is noncollinear. -/
theorem not_isMultiplyPretransitive_three_projectivization
    {m : ℕ} (hm : 3 ≤ m) (F : Type*) [Field F] :
    ¬ MulAction.IsMultiplyPretransitive
      (Matrix.ProjectiveSpecialLinearGroup (Fin m) F) (ℙ F (Fin m → F)) 3 := fun h3 ↦ by
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  let i₂ : Fin m := ⟨2, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  have hi₀₂ : i₀ ≠ i₂ := by simp [i₀, i₂]
  have hi₁₂ : i₁ ≠ i₂ := by simp [i₁, i₂]
  let e₀ : Fin m → F := Pi.single i₀ 1
  let e₁ : Fin m → F := Pi.single i₁ 1
  let e₂ : Fin m → F := Pi.single i₂ 1
  let e₀₁ : Fin m → F := e₀ + e₁
  have he₀ : e₀ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have he₁ : e₁ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have he₂ : e₂ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  have he₀₁ : e₀₁ ≠ 0 := fun h ↦ by
    have h0 := congrFun h i₀
    simp [e₀₁, e₀, e₁, hi₀₁] at h0
  let p₀ : ℙ F (Fin m → F) := Projectivization.mk F e₀ he₀
  let p₁ : ℙ F (Fin m → F) := Projectivization.mk F e₁ he₁
  let p₂ : ℙ F (Fin m → F) := Projectivization.mk F e₂ he₂
  let p₀₁ : ℙ F (Fin m → F) := Projectivization.mk F e₀₁ he₀₁
  have hp₀₁ : p₀ ≠ p₁ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F e₀ e₁ he₀ he₁).mp h
    have h0 := congrFun ha i₀
    simp [e₀, e₁, hi₀₁.symm] at h0
  have hp₀₂ : p₀ ≠ p₂ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F e₀ e₂ he₀ he₂).mp h
    have h0 := congrFun ha i₀
    simp [e₀, e₂, hi₀₂.symm] at h0
  have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F e₁ e₂ he₁ he₂).mp h
    have h1 := congrFun ha i₁
    simp [e₁, e₂, hi₁₂.symm] at h1
  have hp₀_₀₁ : p₀ ≠ p₀₁ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F e₀ e₀₁ he₀ he₀₁).mp h
    have h1 := congrFun ha i₁
    simp [e₀, e₁, e₀₁, hi₀₁.symm, Units.smul_def] at h1
  have hp₁_₀₁ : p₁ ≠ p₀₁ := fun h ↦ by
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F e₁ e₀₁ he₁ he₀₁).mp h
    have h0 := congrFun ha i₀
    simp [e₀, e₁, e₀₁, hi₀₁, Units.smul_def] at h0
  let u := embFinThreeProj hp₀₁ hp₀_₀₁ hp₁_₀₁
  let v := embFinThreeProj hp₀₁ hp₀₂ hp₁₂
  obtain ⟨gbar, hgbar⟩ := (MulAction.isMultiplyPretransitive_iff.mp h3) u v
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective gbar
  have hg0 : g • p₀ = p₀ := DFunLike.congr_fun hgbar 0
  have hg1 : g • p₁ = p₁ := DFunLike.congr_fun hgbar 1
  have hg2 : g • p₀₁ = p₂ := DFunLike.congr_fun hgbar 2
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at hg0 hg1 hg2
  obtain ⟨a₀, ha₀⟩ := hg0
  obtain ⟨a₁, ha₁⟩ := hg1
  obtain ⟨a₂, ha₂⟩ := hg2
  have hge₀ : (g • e₀) i₂ = 0 := by
    rw [← ha₀]; simp [e₀, hi₀₂.symm]
  have hge₁ : (g • e₁) i₂ = 0 := by
    rw [← ha₁]; simp [e₁, hi₁₂.symm]
  have hge₂ := congrFun ha₂ i₂
  have hadd : (g • e₀₁) i₂ = (g • e₀) i₂ + (g • e₁) i₂ := by
    change (g • (e₀ + e₁)) i₂ = _; rw [smul_add, Pi.add_apply]
  rw [hadd, hge₀, hge₁, add_zero] at hge₂
  simp [e₂, Units.smul_def] at hge₂

/-- For a finite field `F` with `4 ≤ Nat.card F`, no group `S ≃* PSL(2, F)` acts $4$-pretransitively
on a finite set `Ω` of cardinality `Nat.card F + 1`. -/
theorem not_isMultiplyPretransitive_four_fin_two_of_card_eq
    {S Ω : Type*} [Group S] [MulAction S Ω] [Finite Ω]
    (F : Type*) [Field F] [Finite F] (hF : 4 ≤ Nat.card F)
    (hΩ : Nat.card Ω = Nat.card F + 1)
    (eS : S ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) F)
    (h4 : MulAction.IsMultiplyPretransitive S Ω 4) : False := by
  cases nonempty_fintype F
  have : Finite S := Finite.of_equiv _ eS.symm.toEquiv
  set q := Nat.card F
  have hle1 : (Nat.card Ω).descFactorial 4 ≤ Nat.card S :=
    MulAction.descFactorial_le_natCard_of_isMultiplyPretransitive (by omega) h4
  have hle2 : Nat.card S ≤ Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) := by
    rw [Nat.card_congr eS.toEquiv]
    exact Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective _)
  have hsl : Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) = (q + 1) * q * (q - 1) := by
    rw [Matrix.SpecialLinearGroup.natCard_fin_two F]
    have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      simpa only [one_pow] using Nat.sq_sub_sq q 1
    change q * (q ^ 2 - 1) = (q + 1) * q * (q - 1)
    rw [hsq]; ring
  have hdf : (Nat.card Ω).descFactorial 4 = (q + 1) * q * (q - 1) * (q - 2) := by
    rw [hΩ]
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.add_sub_cancel]
    have hs1 : q + 1 - 2 = q - 1 := by omega
    have hs2 : q + 1 - 3 = q - 2 := by omega
    rw [hs1, hs2]; ring
  have hpos : 0 < (q + 1) * q * (q - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hlt : (q + 1) * q * (q - 1) * 1 < (q + 1) * q * (q - 1) * (q - 2) :=
    Nat.mul_lt_mul_of_pos_left (by omega : 1 < q - 2) hpos
  omega

private lemma pow_char_eq_one_of_mem_lineStab {m p : ℕ} {F : Type*} [Field F] [CharP F p]
    {v : Fin m → F} {A : Matrix.SpecialLinearGroup (Fin m) F}
    (hA : A ∈ Matrix.SpecialLinearGroup.lineStab (Submodule.span F {v})) :
    A ^ p = 1 := by
  have hAv : A • v = v := Matrix.SpecialLinearGroup.lineStab_fix_of_span v A hA
  have hpow : ∀ (k : ℕ) (w : Fin m → F), (A ^ k) • w = w + (k : F) • (A • w - w) := by
    intro k
    induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hA w)
      have hfix_diff : A • (A • w - w) = A • w - w := by
        rw [← hc, smul_comm, hAv]
      rw [pow_succ', mul_smul, ih w, smul_add, smul_comm A (k : F), hfix_diff, Nat.cast_add,
        Nat.cast_one, add_smul, one_smul]
      abel
  have hp_smul : ∀ w : Fin m → F, (A ^ p) • w = w := fun w ↦ by
    rw [hpow p w, CharP.cast_eq_zero F p, zero_smul, add_zero]
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have hj := congrFun (hp_smul (Pi.single j 1)) i
  change (A ^ p).val.mulVec (Pi.single j 1) i = (Pi.single j (1 : F) : Fin m → F) i at hj
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hj
  simpa only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply, Pi.single_apply,
    eq_comm] using hj

/-- For `3 ≤ m` and a finite field `F` of prime characteristic `p`, no group
`S ≃* Matrix.ProjectiveSpecialLinearGroup (Fin m) F` acts faithfully and $3$-pretransitively on a
finite set `Ω` of cardinality `(Nat.card F ^ m - 1) / (Nat.card F - 1)`. -/
theorem not_isMultiplyPretransitive_three_of_card_eq
    {S Ω : Type*} [Group S] [MulAction S Ω] [FaithfulSMul S Ω] [Finite Ω]
    {m p : ℕ} (hm : 3 ≤ m) (hp : p.Prime)
    (F : Type*) [Field F] [Finite F] [CharP F p]
    (hΩ : Nat.card Ω = (Nat.card F ^ m - 1) / (Nat.card F - 1))
    (eS : S ≃* Matrix.ProjectiveSpecialLinearGroup (Fin m) F)
    (h3S : MulAction.IsMultiplyPretransitive S Ω 3) : False := by
  classical
  cases nonempty_fintype F
  cases nonempty_fintype Ω
  let G := Matrix.ProjectiveSpecialLinearGroup (Fin m) F
  let P := ℙ F (Fin m → F)
  cases nonempty_fintype G
  let : MulAction G Ω := MulAction.compHom Ω eS.symm.toMonoidHom
  have hsmulG : ∀ (g : G) (ω : Ω), g • ω = eS.symm g • ω := fun _ _ ↦ rfl
  have : FaithfulSMul G Ω := ⟨fun {g₁ g₂} h ↦ eS.symm.injective (eq_of_smul_eq_smul h)⟩
  have h3G : MulAction.IsMultiplyPretransitive G Ω 3 := by
    let f : Ω →ₑ[eS.toMonoidHom] Ω :=
      { toFun := id
        map_smul' := fun s ω ↦ by simp [hsmulG] }
    exact MulAction.IsPretransitive.of_embedding (f := f) Function.surjective_id
  have hP_eq : Nat.card P = Nat.card Ω := by
    rw [Projectivization.card'' F (Fin m → F), Nat.card_fun, Nat.card_fin, hΩ]
  have hP_sum : Nat.card P = ∑ i ∈ Finset.range m, Nat.card F ^ i :=
    Projectivization.card_of_finrank F (Fin m → F) (Module.finrank_fin_fun F)
  have hq2 : 2 ≤ Nat.card F := Finite.one_lt_card
  have h7P : 7 ≤ Nat.card P := by
    rw [hP_sum]
    have hsub : ∑ i ∈ Finset.range 3, Nat.card F ^ i ≤ ∑ i ∈ Finset.range m, Nat.card F ^ i :=
      Finset.sum_le_sum_of_subset (Finset.range_mono hm)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one] at hsub
    nlinarith
  have hpdvd_q : p ∣ Nat.card F := by
    let u1 : Multiplicative F := Multiplicative.ofAdd (1 : F)
    have hu1_pow : u1 ^ p = 1 := by
      rw [← ofAdd_nsmul, nsmul_one, CharP.cast_eq_zero F p, ofAdd_zero]
    have hu1_ne : u1 ≠ 1 := fun h ↦ one_ne_zero (Multiplicative.ofAdd.injective h)
    have hord : orderOf u1 = p :=
      (hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu1_pow)).resolve_left
        (fun h1 ↦ hu1_ne (orderOf_eq_one_iff.mp h1))
    rw [← hord, Nat.card_congr (Multiplicative.ofAdd : F ≃ Multiplicative F)]
    exact orderOf_dvd_natCard (x := u1)
  have hcop : Nat.Coprime (Nat.card Ω) p := by
    rw [← hP_eq, hP_sum, Nat.coprime_comm, hp.coprime_iff_not_dvd]
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ', pow_zero]
    have hdvd_tail : p ∣ ∑ k ∈ Finset.range d, Nat.card F ^ (k + 1) :=
      Finset.dvd_sum fun k _ ↦ hpdvd_q.trans (dvd_pow_self _ (Nat.succ_ne_zero k))
    intro hdvd_all
    exact hp.not_dvd_one ((Nat.dvd_add_right hdvd_tail).mp hdvd_all)
  let i₀ : Fin m := ⟨0, by omega⟩
  let i₁ : Fin m := ⟨1, by omega⟩
  have hij : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : Fin m → F := Pi.single i₀ 1
  have he₀ : e₀ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  let p₀ : P := Projectivization.mk F e₀ he₀
  let H : Subgroup G := MulAction.stabilizer G p₀
  let T : Subgroup G := PSL.iwasawaT p₀
  have hT_le_H : T ≤ H := by
    rintro _ ⟨A, hA, rfl⟩
    rw [MulAction.mem_stabilizer_iff, QuotientGroup.mk'_apply, smul_proj_mk]
    have hA' : A ∈ Matrix.SpecialLinearGroup.lineStab (Submodule.span F {e₀}) := by
      simpa only [p₀, Projectivization.submodule_mk] using
        (show A ∈ Matrix.SpecialLinearGroup.lineStab p₀.submodule from hA)
    have hAe₀ : A • e₀ = e₀ := Matrix.SpecialLinearGroup.lineStab_fix_of_span e₀ A hA'
    rw [Projectivization.smul_mk]
    exact (Projectivization.mk_eq_mk_iff F _ _ _ _).mpr ⟨1, by simpa using hAe₀.symm⟩
  let T₀ : Subgroup H := T.subgroupOf H
  have hT₀_norm : T₀.Normal := by
    refine ⟨fun t ht h ↦ ?_⟩
    change (h * t * h⁻¹).val ∈ T
    obtain ⟨g_SL, hg_SL⟩ := QuotientGroup.mk_surjective h.val
    have hgp : g_SL • p₀ = p₀ := by
      have hh := MulAction.mem_stabilizer_iff.mp h.property
      rwa [← hg_SL, smul_proj_mk] at hh
    have hconj : MulAut.conj h.val • T = T := by
      rw [← hg_SL, ← PSL.iwasawaT_map_conj, ← Matrix.SpecialLinearGroup.lineStab_smul,
        ← PSL.smul_submodule, hgp]
    rw [← hconj]
    exact ⟨t.val, ht, rfl⟩
  have hT₀_p : IsPGroup p T₀ := fun t ↦ by
    obtain ⟨A, hA, hAt⟩ := t.property
    have hA' : A ∈ Matrix.SpecialLinearGroup.lineStab (Submodule.span F {e₀}) := by
      simpa only [p₀, Projectivization.submodule_mk] using
        (show A ∈ Matrix.SpecialLinearGroup.lineStab p₀.submodule from hA)
    have hAp : A ^ p = 1 := pow_char_eq_one_of_mem_lineStab hA'
    refine ⟨1, ?_⟩
    rw [pow_one]
    apply Subtype.ext; apply Subtype.ext
    change (H.subtype t.val) ^ p = 1
    rw [← hAt, ← map_pow, hAp, map_one]
  have hT₀_ne : T₀ ≠ ⊥ := by
    let A₀ : Matrix.SpecialLinearGroup (Fin m) F := Matrix.SpecialLinearGroup.transvection hij 1
    have hA₀ : A₀ ∈ Matrix.SpecialLinearGroup.lineStab p₀.submodule := by
      rw [show p₀.submodule = Submodule.span F {e₀} from Projectivization.submodule_mk e₀ he₀]
      exact SL2Gen.transvection_mem_lineStab hij 1
    let x₀ : G := QuotientGroup.mk A₀
    have hx₀T : x₀ ∈ T := ⟨A₀, hA₀, rfl⟩
    have hx₀1 : x₀ ≠ 1 := fun h1 ↦ one_ne_zero (α := F) <| by
      rwa [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.transvection_mem_center_iff] at h1
    intro hbot
    have hmem : (⟨x₀, hT_le_H hx₀T⟩ : H) ∈ T₀ := hx₀T
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hx₀1 (congrArg Subtype.val hmem)
  have horb2 : 2 ≤ Nat.card (MulAction.orbitRel.Quotient G (Ω × P)) := by
    by_contra hlt2
    cases nonempty_fintype P
    have hcard_le1 : Fintype.card (MulAction.orbitRel.Quotient G (Ω × P)) ≤ 1 := by
      rw [← Nat.card_eq_fintype_card]; omega
    have hsub : Subsingleton (MulAction.orbitRel.Quotient G (Ω × P)) :=
      Fintype.card_le_one_iff_subsingleton.mp hcard_le1
    have htrH : ∀ ω₁ ω₂ : Ω, ∃ h : H, (h : G) • ω₁ = ω₂ := fun ω₁ ω₂ ↦ by
      obtain ⟨g, hg⟩ := Quotient.exact
        (Subsingleton.elim (⟦(ω₂, p₀)⟧ : MulAction.orbitRel.Quotient G (Ω × P)) ⟦(ω₁, p₀)⟧)
      exact ⟨⟨g, MulAction.mem_stabilizer_iff.mpr (congrArg Prod.snd hg)⟩,
        congrArg Prod.fst hg⟩
    have hΩ_pos : 0 < Nat.card Ω := by omega
    obtain ⟨ω₀⟩ : Nonempty Ω := (Nat.card_pos_iff.mp hΩ_pos).1
    let : MulAction T₀ Ω := MulAction.compHom Ω (H.subtype.comp T₀.subtype)
    cases nonempty_fintype T₀
    have horb_eq : ∀ ω : Ω,
        Nat.card (MulAction.orbit T₀ ω) = Nat.card (MulAction.orbit T₀ ω₀) := fun ω ↦ by
      obtain ⟨h, rfl⟩ := htrH ω₀ ω
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨(h⁻¹ : G) • x.val, by
            obtain ⟨t, ht⟩ := x.property
            have hmem' : h⁻¹ * t.val * h ∈ T₀ := by
              simpa only [inv_inv] using hT₀_norm.conj_mem t.val t.property h⁻¹
            refine ⟨⟨h⁻¹ * t.val * h, hmem'⟩, ?_⟩
            change ((h⁻¹ : G) * t.val.val * (h : G)) • ω₀ = (h⁻¹ : G) • x.val
            rw [mul_smul, mul_smul, show t.val.val • ((h : G) • ω₀) = x.val from ht]⟩
          invFun := fun y ↦ ⟨(h : G) • y.val, by
            obtain ⟨t, ht⟩ := y.property
            refine ⟨⟨h * t.val * h⁻¹, hT₀_norm.conj_mem t.val t.property h⟩, ?_⟩
            change ((h : G) * t.val.val * (h⁻¹ : G)) • ((h : G) • ω₀) = (h : G) • y.val
            rw [mul_smul, mul_smul, inv_smul_smul, show t.val.val • ω₀ = y.val from ht]⟩
          left_inv := fun x ↦ Subtype.ext (smul_inv_smul (h : G) x.val)
          right_inv := fun y ↦ Subtype.ext (inv_smul_smul (h : G) y.val) }
    set r := Nat.card (MulAction.orbit T₀ ω₀)
    have hrdvd_Ω : r ∣ Nat.card Ω := by
      have hpart := Fintype.card_congr
        (Equiv.sigmaFiberEquiv (Quotient.mk'' : Ω → MulAction.orbitRel.Quotient T₀ Ω))
      have hfib : ∀ q : MulAction.orbitRel.Quotient T₀ Ω,
          Fintype.card {ω : Ω // (⟦ω⟧ : MulAction.orbitRel.Quotient T₀ Ω) = q} = r :=
        fun q ↦ Quotient.inductionOn q fun ω ↦ by
          rw [← Nat.card_eq_fintype_card,
            Nat.card_congr (Equiv.subtypeEquivRight (q := fun x ↦ x ∈ MulAction.orbit T₀ ω)
              fun x ↦ ⟨fun hq ↦ Quotient.exact hq, fun ht ↦ Quotient.sound ht⟩),
            horb_eq ω]
      rw [Nat.card_eq_fintype_card, ← hpart, Fintype.card_sigma]
      simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      exact dvd_mul_left r _
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hT₀_p
    have hrdvd_pk : r ∣ p ^ k := by
      have hos := MulAction.card_orbit_mul_card_stabilizer_eq_card_group T₀ ω₀
      rw [← Nat.card_eq_fintype_card (α := MulAction.orbit T₀ ω₀),
        ← Nat.card_eq_fintype_card (α := T₀), hk] at hos
      exact ⟨_, hos.symm⟩
    have hr1 : r = 1 := Nat.eq_one_of_dvd_coprimes (hcop.pow_right k) hrdvd_Ω hrdvd_pk
    have htriv : ∀ (t : T₀) (ω : Ω), (t.val.val : G) • ω = ω := fun t ω ↦ by
      have hc : Fintype.card (MulAction.orbit T₀ ω) ≤ 1 := by
        rw [← Nat.card_eq_fintype_card, horb_eq ω, hr1]
      have : Subsingleton (MulAction.orbit T₀ ω) := Fintype.card_le_one_iff_subsingleton.mp hc
      exact congrArg Subtype.val
        (Subsingleton.elim (⟨t • ω, ⟨t, rfl⟩⟩ : MulAction.orbit T₀ ω)
          ⟨ω, MulAction.mem_orbit_self ω⟩)
    refine hT₀_ne (eq_bot_iff.mpr fun t ht ↦ Subgroup.mem_bot.mpr ?_)
    have hg1 : (t.val : G) = 1 :=
      eq_of_smul_eq_smul fun ω ↦ (htriv ⟨t, ht⟩ ω).trans (one_smul G ω).symm
    exact Subtype.ext hg1
  have h3P : MulAction.IsMultiplyPretransitive G P 3 :=
    MulAction.isMultiplyPretransitive_three_of_two_pretransitive_of_two_le_orbits
      (by omega : 3 ≤ Nat.card Ω) (by omega : 2 ≤ Nat.card P) h3G
      (isMultiplyPretransitive_two_projectivization (Fin m) F) horb2
  exact not_isMultiplyPretransitive_three_projectivization hm F h3P

end Matrix.ProjectiveSpecialLinearGroup

/-! ### Section 2: Symplectic transvections and non-4-transitivity of `Sp_{2m}(𝔽_2)` -/

namespace Matrix.SymplecticGroup

open PaperLib.Matrix.SymplecticGroup

private lemma stdSympForm_add_left {g : ℕ} {K : Type*} [CommRing K]
    (u₁ u₂ v : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K (u₁ + u₂) v = stdSympForm g K u₁ v + stdSympForm g K u₂ v :=
  add_dotProduct u₁ u₂ _

private lemma stdSympForm_add_right {g : ℕ} {K : Type*} [CommRing K]
    (u v₁ v₂ : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K u (v₁ + v₂) = stdSympForm g K u v₁ + stdSympForm g K u v₂ := by
  rw [stdSympForm_def, Matrix.mulVec_add, dotProduct_add]; rfl

private lemma stdSympForm_smul_left {g : ℕ} {K : Type*} [CommRing K] (c : K)
    (u v : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K (c • u) v = c * stdSympForm g K u v :=
  smul_dotProduct c u _

private lemma stdSympForm_smul_right {g : ℕ} {K : Type*} [CommRing K] (c : K)
    (u v : (Fin g ⊕ Fin g) → K) :
    stdSympForm g K u (c • v) = c * stdSympForm g K u v := by
  rw [stdSympForm_def, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; rfl

private lemma transvMat_mulVec {m : ℕ} {K : Type*} [CommRing K]
    (v u : (Fin m ⊕ Fin m) → K) :
    (1 + Matrix.vecMulVec v (Matrix.vecMul v (Matrix.J (Fin m) K))).mulVec u =
      u + stdSympForm m K v u • v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, mul_assoc, ← Finset.mul_sum]
  change u i + v i * dotProduct (Matrix.vecMul v (Matrix.J (Fin m) K)) u =
    u i + stdSympForm m K v u * v i
  rw [← Matrix.dotProduct_mulVec, mul_comm]; rfl

private lemma matrix_eq_of_dotProduct_mulVec {ι K : Type*} [Fintype ι]
    [CommRing K] {M₁ M₂ : Matrix ι ι K}
    (h : ∀ u w : ι → K, dotProduct u (M₁.mulVec w) = dotProduct u (M₂.mulVec w)) :
    M₁ = M₂ := by
  classical
  ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply, single_dotProduct, one_mul] using hij

/-- The symplectic transvection $t_v = I + v (v^{\mathsf{T}} J_m) \in \mathrm{Sp}_{2m}(K)$ along
`v : (Fin m ⊕ Fin m) → K`, acting by $u \mapsto u + \omega(v, u) v$. -/
def sympTransv {m : ℕ} {K : Type*} [CommRing K] (v : (Fin m ⊕ Fin m) → K) :
    Matrix.symplecticGroup (Fin m) K :=
  ⟨1 + Matrix.vecMulVec v (Matrix.vecMul v (Matrix.J (Fin m) K)), by
    rw [_root_.SymplecticGroup.mem_iff']
    set T : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
      1 + Matrix.vecMulVec v (Matrix.vecMul v (Matrix.J (Fin m) K))
    refine matrix_eq_of_dotProduct_mulVec fun u w ↦ ?_
    have hLHS : dotProduct u ((Tᵀ * Matrix.J (Fin m) K * T).mulVec w) =
        stdSympForm m K (T.mulVec u) (T.mulVec w) := by
      rw [stdSympForm_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hLHS, ← stdSympForm_def m K u w, transvMat_mulVec, transvMat_mulVec,
      stdSympForm_add_left, stdSympForm_add_right, stdSympForm_add_right,
      stdSympForm_smul_left, stdSympForm_smul_left, stdSympForm_smul_right,
      stdSympForm_smul_right, stdSympForm_self, stdSympForm_antisymm u v]
    ring⟩

/-- Underlying matrix of `Matrix.SymplecticGroup.sympTransv`. -/
theorem coe_sympTransv {m : ℕ} {K : Type*} [CommRing K] (v : (Fin m ⊕ Fin m) → K) :
    (sympTransv v : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) =
      1 + Matrix.vecMulVec v (Matrix.vecMul v (Matrix.J (Fin m) K)) := by rfl

/-- Action of `sympTransv v` on vectors via `Matrix.mulVec`. -/
@[simp, grind =]
theorem sympTransv_mulVec {m : ℕ} {K : Type*} [CommRing K] (v u : (Fin m ⊕ Fin m) → K) :
    (sympTransv v).val.mulVec u = u + stdSympForm m K v u • v :=
  transvMat_mulVec v u

/-- In characteristic $2$, every symplectic transvection `sympTransv v` is an involution. -/
@[simp, grind =]
theorem sympTransv_mul_self {m : ℕ} {K : Type*} [CommRing K] [CharP K 2]
    (v : (Fin m ⊕ Fin m) → K) :
    sympTransv v * sympTransv v = 1 := by
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have hj := congrFun (show (sympTransv v * sympTransv v).val.mulVec (Pi.single j 1) =
      Pi.single j 1 by
    change ((sympTransv v).val * (sympTransv v).val).mulVec (Pi.single j 1) = Pi.single j 1
    rw [← Matrix.mulVec_mulVec, sympTransv_mulVec, sympTransv_mulVec, stdSympForm_add_right,
      stdSympForm_smul_right, stdSympForm_self, mul_zero, add_zero, add_assoc, ← add_smul]
    have h2 : stdSympForm m K v (Pi.single j 1) + stdSympForm m K v (Pi.single j 1) = 0 := by
      rw [← two_mul, show (2 : K) = ((2 : ℕ) : K) by norm_num, CharP.cast_eq_zero K 2, zero_mul]
    rw [h2, zero_smul, add_zero]) i
  rw [Matrix.mulVec_single_one, Matrix.col_apply] at hj
  simpa only [Submonoid.coe_one, Matrix.one_apply, Pi.single_apply, eq_comm] using hj

/-- Conjugation equivariance of symplectic transvections:
`g * sympTransv v * g⁻¹ = sympTransv (g.mulVec v)`. -/
theorem conj_sympTransv {m : ℕ} {K : Type*} [CommRing K]
    (g : Matrix.symplecticGroup (Fin m) K) (v : (Fin m ⊕ Fin m) → K) :
    g * sympTransv v * g⁻¹ = sympTransv (g.val.mulVec v) := by
  have hmul_inv : ∀ u : (Fin m ⊕ Fin m) → K, g.val.mulVec ((g⁻¹).val.mulVec u) = u := fun u ↦ by
    rw [Matrix.mulVec_mulVec]
    have h1 : g.val * (g⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel g)
    rw [h1, Matrix.one_mulVec]
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have hj : (g * sympTransv v * g⁻¹).val.mulVec (Pi.single j 1) =
      (sympTransv (g.val.mulVec v)).val.mulVec (Pi.single j 1) := by
    change (g.val * (sympTransv v).val * (g⁻¹).val).mulVec (Pi.single j 1) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sympTransv_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, hmul_inv, sympTransv_mulVec]
    have hform : stdSympForm m K v ((g⁻¹).val.mulVec (Pi.single j 1)) =
        stdSympForm m K (g.val.mulVec v) (Pi.single j 1) := by
      rw [← stdSympForm_mulVec g v ((g⁻¹).val.mulVec (Pi.single j 1)), hmul_inv]
    rw [hform]
  have hji := congrFun hj i
  rwa [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_single_one,
    Matrix.col_apply] at hji

/-- Over a commutative ring without nonzero zero divisors, `sympTransv v = 1 ↔ v = 0`. -/
@[simp, grind =]
theorem sympTransv_eq_one_iff {m : ℕ} {K : Type*} [CommRing K] [NoZeroDivisors K]
    {v : (Fin m ⊕ Fin m) → K} :
    sympTransv v = 1 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun hv ↦ ?_⟩
  · ext i
    let u : (Fin m ⊕ Fin m) → K := (-Matrix.J (Fin m) K).mulVec (Pi.single i 1)
    have hu : (sympTransv v).val.mulVec u = u := by
      rw [congrArg Subtype.val h]; exact Matrix.one_mulVec u
    rw [sympTransv_mulVec, add_eq_left] at hu
    have hform : stdSympForm m K v u = v i := by
      rw [stdSympForm_def, Matrix.mulVec_mulVec, Matrix.mul_neg, Matrix.J_squared, neg_neg,
        Matrix.one_mulVec, dotProduct_single, mul_one]
    have hvi := congrFun hu i
    rw [hform, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_self_eq_zero] at hvi
    exact hvi
  · subst hv
    refine Subtype.ext ?_
    simp [coe_sympTransv]

/-- For `3 ≤ m`, no group `S ≃* Matrix.symplecticGroup (Fin m) (ZMod 2)` acts faithfully and
$4$-pretransitively on a finite set `Ω` of cardinality `2 ^ (m - 1) * (2 ^ m + 1)` or
`2 ^ (m - 1) * (2 ^ m - 1)`. -/
theorem not_isMultiplyPretransitive_four_of_card_eq
    {S Ω : Type*} [Group S] [MulAction S Ω] [FaithfulSMul S Ω] [Finite Ω]
    {m n : ℕ} (hm : 3 ≤ m)
    (hn : n = 2 ^ (m - 1) * (2 ^ m + 1) ∨ n = 2 ^ (m - 1) * (2 ^ m - 1))
    (hΩ : Nat.card Ω = n)
    (eS : S ≃* Matrix.symplecticGroup (Fin m) (ZMod 2))
    (h4 : MulAction.IsMultiplyPretransitive S Ω 4) : False := by
  classical
  have : Finite S := Finite.of_equiv _ eS.symm.toEquiv
  let e₀ : (Fin m ⊕ Fin m) → ZMod 2 := Pi.single (Sum.inl ⟨0, by omega⟩) 1
  have he₀ : e₀ ≠ 0 := Pi.single_ne_zero_iff.mpr one_ne_zero
  let t₀ : Matrix.symplecticGroup (Fin m) (ZMod 2) := sympTransv e₀
  have ht₀1 : t₀ ≠ 1 := sympTransv_eq_one_iff.not.mpr he₀
  have ht₀2 : t₀ * t₀ = 1 := sympTransv_mul_self e₀
  let t : S := eS.symm t₀
  have ht1 : t ≠ 1 := fun h ↦ ht₀1 (by simpa [t] using congrArg eS h)
  have ht2 : t * t = 1 := by rw [← map_mul, ht₀2, map_one]
  let C : Set S := {s : S | ∃ g : S, g * t * g⁻¹ = s}
  have hC_le : Nat.card C ≤ 2 ^ (2 * m) - 1 := by
    let ψ : C → {v : (Fin m ⊕ Fin m) → ZMod 2 // v ≠ 0} := fun s ↦
      ⟨(eS s.property.choose).val.mulVec e₀, fun h0 ↦ he₀ <| by
        have hinv : ((eS s.property.choose)⁻¹).val.mulVec
            ((eS s.property.choose).val.mulVec e₀) = e₀ := by
          rw [Matrix.mulVec_mulVec,
            show ((eS s.property.choose)⁻¹).val * (eS s.property.choose).val = 1 from
              congrArg Subtype.val (inv_mul_cancel (eS s.property.choose)),
            Matrix.one_mulVec]
        rw [h0, Matrix.mulVec_zero] at hinv
        exact hinv.symm⟩
    have hψ_inj : Function.Injective ψ := fun s₁ s₂ hEq ↦ by
      have hsymp : ∀ s : C, sympTransv (ψ s).val = eS s.val := fun s ↦ by
        rw [← conj_sympTransv (eS s.property.choose) e₀]
        change eS s.property.choose * t₀ * (eS s.property.choose)⁻¹ = eS s.val
        have hs := congrArg eS s.property.choose_spec
        simpa [t, map_mul, map_inv] using hs
      have heS : eS s₁.val = eS s₂.val := by
        rw [← hsymp s₁, ← hsymp s₂, congrArg Subtype.val hEq]
      exact Subtype.ext (eS.injective heS)
    have hcard_nz : Nat.card {v : (Fin m ⊕ Fin m) → ZMod 2 // v ≠ 0} = 2 ^ (2 * m) - 1 := by
      rw [Nat.card_eq_fintype_card]
      simp [two_mul]
    exact hcard_nz ▸ Nat.card_le_card_of_injective ψ hψ_inj
  set a := 2 ^ (m - 1)
  have ha4 : 4 ≤ a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ m - 1)
  have h2m : 2 ^ m = 2 * a := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  have h22m : 2 ^ (2 * m) = 4 * a * a := by
    rw [pow_mul', h2m]; ring
  have hn_ge : 3 * a + 4 ≤ n := by
    have hlow : a * (2 * a - 1) ≤ n := by
      rcases hn with rfl | rfl
      · rw [h2m]; exact Nat.mul_le_mul_left a (by omega)
      · rw [h2m]
    have hsub : 3 * a + 4 ≤ a * (2 * a - 1) := by
      obtain ⟨d, hd⟩ : ∃ d, a = d + 4 := ⟨a - 4, by omega⟩
      rw [hd]
      have h1 : 2 * (d + 4) - 1 = 2 * d + 7 := by omega
      rw [h1]; nlinarith
    exact le_trans hsub hlow
  have h4n : 4 ≤ Nat.card Ω := by omega
  have hinv := MulAction.le_natCard_conj_of_involution_of_isMultiplyPretransitive_four
    h4n h4 ht1 ht2
  rw [hΩ] at hinv
  rw [h22m] at hC_le
  rcases hinv with hb1 | hb2
  · have h1 : (3 * a + 4) * (3 * a + 3) ≤ n * (n - 1) := Nat.mul_le_mul hn_ge (by omega)
    have h2 : n * (n - 1) ≤ 2 * (4 * a * a - 1) := le_trans hb1 (Nat.mul_le_mul_left 2 hC_le)
    have h3 : 2 * (4 * a * a - 1) ≤ 8 * a * a :=
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)).trans_eq (by ring)
    nlinarith
  · have h1 : (3 * a + 2) * (3 * a + 1) ≤ (n - 2) * (n - 3) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (n - 2) * (n - 3) ≤ 4 * a * a - 1 := le_trans hb2 hC_le
    have h3 : 4 * a * a - 1 ≤ 4 * a * a := Nat.sub_le _ _
    nlinarith

end Matrix.SymplecticGroup
