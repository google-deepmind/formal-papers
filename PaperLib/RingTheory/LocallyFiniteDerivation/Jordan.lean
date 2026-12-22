module

public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
public import PaperLib.RingTheory.LocallyFiniteDerivation.Basic
public import PaperLib.RingTheory.LocallyFiniteDerivation.Isotropy

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Functoriality

/-!
# Additive Jordan–Chevalley Decomposition for Locally Finite Derivations

This module constructs the canonical global additive Jordan–Chevalley decomposition
`D = D.lfSemisimplePart hD + D.lfNilpotentPart hD` of a locally finite derivation `D` on a
commutative algebra `A` over a perfect field `K`:

1. **Shared finite-dimensional stability helpers (`Module.End`)**: finite-dimensional nilpotence
   descent, joint stable finite-dimensional subspaces for commuting locally finite / locally
   nilpotent endomorphisms, and finite-dimensional stable envelopes.
2. **Locally semisimple actions (`Derivation.IsLocallySemisimple`)**: characterization via
   restrictions to finite-dimensional stable subspaces and equivalence with global semisimplicity
   over algebraically closed fields.
3. **Canonical additive Jordan–Chevalley parts (`Derivation.lfSemisimplePart`,
   `Derivation.lfNilpotentPart`)**: global derivation axioms via Kronecker sums on tensor
   products, local nilpotence of `D_n`, local (and over `IsAlgClosed K`, global) semisimplicity of
   `D_s`, Lie commutation `⁅D_s, D_n⁆ = 0`, uniqueness, conjugation equivariance, and isotropy
   containment.
4. **Non-vacuity witness**: `X_0 ∂_0 + ∂_1` on `ℚ[X_0, X_1]` decomposes into nonzero semisimple
   `X_0 ∂_0` and nonzero locally nilpotent `∂_1`.

## Main declarations

- `Module.End.isNilpotent_restrict_of_forall_pow_eq_zero`,
  `Module.End.exists_joint_stable_finite_submodule`, `Module.End.exists_finite_stable_sup`.
- `Derivation.IsLocallySemisimple`, `Derivation.isLocallySemisimple_def`,
  `Derivation.IsSemisimple.isLocallySemisimple`,
  `Derivation.isLocallySemisimple_iff_isSemisimple`.
- `Derivation.lfSemisimplePart`, `Derivation.lfNilpotentPart`,
  `Derivation.lfSemisimplePart_add_lfNilpotentPart`,
  `Derivation.lfSemisimplePart_apply_eq_restrict`, `Derivation.lfNilpotentPart_apply_eq_restrict`,
  `Derivation.isLocallyNilpotent_lfNilpotentPart`,
  `Derivation.isLocallySemisimple_lfSemisimplePart`,
  `Derivation.isSemisimple_lfSemisimplePart_of_isAlgClosed`,
  `Derivation.lie_lfSemisimplePart_lfNilpotentPart`,
  `Derivation.eq_lfSemisimplePart_and_lfNilpotentPart`,
  `Derivation.commutes_lfSemisimplePart_and_lfNilpotentPart`,
  `Derivation.lfSemisimplePart_conjAlgEquiv`, `Derivation.lfNilpotentPart_conjAlgEquiv`,
  `Derivation.isotropySubgroup_le_isotropySubgroup_lfSemisimplePart`,
  `Derivation.isotropySubgroup_le_isotropySubgroup_lfNilpotentPart`.
- `MvPolynomial.lfSemisimplePart_and_lfNilpotentPart_witness`.

## References

* Luis Cid, Marcelo Veloso, *On isotropy group of locally finite derivations on
  $\mathbb{K}[X,Y]$*, arXiv:2603.23709 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial TensorProduct

/-! ### 1. Shared finite-dimensional nilpotency and joint-orbit helpers -/

namespace Module.End

section Helpers

variable {K A : Type*} [Field K] [AddCommGroup A] [Module K A]

/-- If every vector in `A` is killed by some power of `f`, then the restriction of `f` to any
finite-dimensional `f`-stable subspace `V` is nilpotent. -/
theorem isNilpotent_restrict_of_forall_pow_eq_zero {f : Module.End K A}
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, f x ∈ V)
    (hnil : ∀ x : A, ∃ n : ℕ, (f ^ n) x = 0) :
    IsNilpotent (f.restrict hV) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K (⊤ : Submodule K V))
  have hmem : ∀ v ∈ S, ∃ n : ℕ, ((f.restrict hV) ^ n) v = 0 := fun v _ ↦ by
    obtain ⟨n, hn⟩ := hnil v.val
    refine ⟨n, Subtype.ext ?_⟩
    rw [Module.End.pow_restrict, LinearMap.coe_restrict_apply, hn, Submodule.coe_zero]
  choose deg hdeg using hmem
  let N := S.attach.sup fun v ↦ deg v.val v.property
  refine ⟨N, ?_⟩
  apply LinearMap.ext
  rintro ⟨x, hx⟩
  have hxtop : (⟨x, hx⟩ : V) ∈ (⊤ : Submodule K V) := Submodule.mem_top
  rw [← hS] at hxtop
  change ((f.restrict hV) ^ N) ⟨x, hx⟩ = 0
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ by
    rw [map_add, hu, hv, add_zero]) (fun r _ _ hu ↦ by
    rw [map_smul, hu, smul_zero]) hxtop
  intro v hv
  have hv' : v ∈ S := Finset.mem_coe.mp hv
  have hle : deg v hv' ≤ N :=
    Finset.le_sup (f := fun t : S ↦ deg t.val t.property) (Finset.mem_attach S ⟨v, hv'⟩)
  exact Module.End.pow_map_zero_of_le hle (hdeg v hv')

/-- A locally finite endomorphism `f` and a commuting locally nilpotent endomorphism `g` admit a
finite-dimensional jointly stable subspace containing any given vector `a`. -/
theorem exists_joint_stable_finite_submodule {f g : Module.End K A}
    (hf : ∀ a : A, Module.Finite K (orbitSubmodule f a))
    (hg : ∀ a : A, ∃ n : ℕ, (g ^ n) a = 0)
    (hcomm : ∀ x : A, f (g x) = g (f x)) (a : A) :
    ∃ W : Submodule K A, Module.Finite K W ∧ a ∈ W ∧
      (∀ x ∈ W, f x ∈ W) ∧ (∀ x ∈ W, g x ∈ W) := by
  classical
  obtain ⟨N₀, hN₀⟩ := hg a
  let M := max 1 N₀
  let W : Submodule K A := (Finset.range M).sup fun j ↦ orbitSubmodule f ((g ^ j) a)
  refine ⟨W, ?_, ?_, ?_, ?_⟩
  · have hfin : ∀ s : Finset ℕ,
        Module.Finite K (s.sup fun j ↦ orbitSubmodule f ((g ^ j) a) : Submodule K A) :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rw [Finset.sup_empty]; infer_instance
        | insert j s _ ih =>
          rw [Finset.sup_insert]
          have : Module.Finite K (orbitSubmodule f ((g ^ j) a)) := hf _
          have : Module.Finite K (s.sup fun k ↦ orbitSubmodule f ((g ^ k) a) : Submodule K A) := ih
          exact inferInstance
    exact hfin (Finset.range M)
  · have h0 : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
    exact Finset.le_sup (f := fun j ↦ orbitSubmodule f ((g ^ j) a)) h0
      (self_mem_orbitSubmodule f a)
  · intro x hx
    suffices h : ∀ s : Finset ℕ,
        ∀ y ∈ (s.sup fun j ↦ orbitSubmodule f ((g ^ j) a) : Submodule K A),
          f y ∈ (s.sup fun j ↦ orbitSubmodule f ((g ^ j) a) : Submodule K A) from
      h (Finset.range M) x hx
    intro s
    induction s using Finset.induction_on with
    | empty => intro y hy; simp only [Finset.sup_empty, Submodule.mem_bot] at hy; simp [hy]
    | insert j s _ ih =>
      intro y hy
      rw [Finset.sup_insert] at hy ⊢
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (map_mem_orbitSubmodule f hu))
        (Submodule.mem_sup_right (ih v hv))
  · intro x hx
    have hcomm_iter : ∀ (i : ℕ) (y : A), g ((⇑f)^[i] y) = (⇑f)^[i] (g y) := fun i y ↦
      Function.Semiconj.iterate_right (fun z ↦ (hcomm z).symm) i y
    have hsub : ∀ j ∈ Finset.range M, ∀ y ∈ orbitSubmodule f ((g ^ j) a), g y ∈ W := by
      intro j hj y hy
      rw [orbitSubmodule_def] at hy
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ by
        rw [map_add]; exact Submodule.add_mem _ hu hv) (fun r _ _ hu ↦ by
        rw [map_smul]; exact Submodule.smul_mem _ r hu) hy
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [hcomm_iter, ← mul_apply_eq_comp, ← pow_succ']
      have hj_lt : j < M := Finset.mem_range.mp hj
      by_cases hj1 : j + 1 < M
      · exact Finset.le_sup (f := fun k ↦ orbitSubmodule f ((g ^ k) a))
          (Finset.mem_range.mpr hj1) (iterate_mem_orbitSubmodule f _ i)
      · have hle : N₀ ≤ j + 1 := by omega
        rw [Module.End.pow_map_zero_of_le hle hN₀, iterate_map_zero]
        exact Submodule.zero_mem _
    suffices h : ∀ s : Finset ℕ, (∀ j ∈ s, j ∈ Finset.range M) →
        ∀ y ∈ (s.sup fun j ↦ orbitSubmodule f ((g ^ j) a) : Submodule K A), g y ∈ W from
      h (Finset.range M) (fun _ h ↦ h) x hx
    intro s hs
    induction s using Finset.induction_on with
    | empty => intro y hy; simp only [Finset.sup_empty, Submodule.mem_bot] at hy; simp [hy]
    | insert j s _ ih =>
      intro y hy
      rw [Finset.sup_insert] at hy
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _
        (hsub j (hs j (Finset.mem_insert_self j s)) u hu)
        (ih (fun k hk ↦ hs k (Finset.mem_insert_of_mem hk)) v hv)

/-- Every finite-dimensional subspace `V` embeds into a finite-dimensional `f`-stable subspace `W`
when `f` is locally finite. -/
theorem exists_finite_stable_sup (f : Module.End K A)
    (hf : ∀ a : A, Module.Finite K (orbitSubmodule f a))
    (V : Submodule K A) [Module.Finite K V] :
    ∃ W : Submodule K A, Module.Finite K W ∧ V ≤ W ∧ ∀ y ∈ W, f y ∈ W := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K V)
  refine ⟨S.sup (orbitSubmodule f), ?_, ?_, ?_⟩
  · clear hS
    induction S using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; infer_instance
    | insert x s _ ih =>
      rw [Finset.sup_insert]
      have : Module.Finite K (orbitSubmodule f x) := hf x
      have : Module.Finite K (s.sup (orbitSubmodule f) : Submodule K A) := ih
      exact inferInstance
  · rw [← hS, Submodule.span_le]
    intro x hx
    exact (Finset.le_sup (f := orbitSubmodule f) (Finset.mem_coe.mp hx))
      (self_mem_orbitSubmodule f x)
  · clear hS
    intro y hy
    induction S using Finset.induction_on generalizing y with
    | empty => simp only [Finset.sup_empty, Submodule.mem_bot] at hy; simp [hy]
    | insert x s _ ih =>
      rw [Finset.sup_insert] at hy ⊢
      rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (map_mem_orbitSubmodule f hu))
        (Submodule.mem_sup_right (ih v hv))

end Helpers

end Module.End

/-! ### 2. Locally semisimple derivations and additive Jordan–Chevalley decomposition -/

namespace Derivation

section LocallySemisimple

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A `K`-derivation `D` on `A` is *locally semisimple* if `D` is locally finite and its
restriction to every finite-dimensional `D`-stable subspace is semisimple. -/
@[expose] def IsLocallySemisimple (D : Derivation K A A) : Prop :=
  D.IsLocallyFinite ∧
    ∀ (V : Submodule K A) [Module.Finite K V] (hV : ∀ x ∈ V, D x ∈ V),
      Module.End.IsSemisimple (D.toLinearMap.restrict hV)

theorem isLocallySemisimple_def (D : Derivation K A A) :
    D.IsLocallySemisimple ↔
      D.IsLocallyFinite ∧
        ∀ (V : Submodule K A) [Module.Finite K V] (hV : ∀ x ∈ V, D x ∈ V),
          Module.End.IsSemisimple (D.toLinearMap.restrict hV) := Iff.rfl

theorem IsSemisimple.isLocallySemisimple {D : Derivation K A A} (hD : D.IsSemisimple) :
    D.IsLocallySemisimple :=
  ⟨hD.isLocallyFinite, fun V _ hV ↦ hD.restrict_isSemisimple V hV⟩

theorem isLocallySemisimple_iff_isSemisimple [IsAlgClosed K] (D : Derivation K A A) :
    D.IsLocallySemisimple ↔ D.IsSemisimple :=
  (D.isSemisimple_iff_isLocallyFinite_and_forall_submodule).symm

end LocallySemisimple

section AdditiveJordan

variable {K A : Type*} [Field K] [PerfectField K] [CommRing A] [Algebra K A]

private lemma restrict_semisimplePart_eq_of_mem {D : Derivation K A A}
    {V W : Submodule K A} [Module.Finite K V] [Module.Finite K W]
    (hV : ∀ x ∈ V, D x ∈ V) (hW : ∀ x ∈ W, D x ∈ W) {a : A} (haV : a ∈ V) (haW : a ∈ W) :
    (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hV) ⟨a, haV⟩ : A) =
      (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hW) ⟨a, haW⟩ : A) := by
  let U : Submodule K A := V ⊔ W
  have hU : ∀ x ∈ U, D x ∈ U := fun x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hV v hv))
      (Submodule.mem_sup_right (hW w hw))
  let iV : V →ₗ[K] U := Submodule.inclusion le_sup_left
  let iW : W →ₗ[K] U := Submodule.inclusion le_sup_right
  have hiV : iV ∘ₗ (D.toLinearMap.restrict hV) = (D.toLinearMap.restrict hU) ∘ₗ iV :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have hiW : iW ∘ₗ (D.toLinearMap.restrict hW) = (D.toLinearMap.restrict hU) ∘ₗ iW :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have h1 := LinearMap.congr_fun
    (PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq hiV) ⟨a, haV⟩
  have h2 := LinearMap.congr_fun
    (PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq hiW) ⟨a, haW⟩
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm

private noncomputable def lfSemisimplePartFun (D : Derivation K A A) (hD : D.IsLocallyFinite)
    (a : A) : A :=
  have : Module.Finite K (D.orbitSubmodule a) := hD a
  (PaperLib.Module.End.semisimplePart
    (D.toLinearMap.restrict fun _ hx ↦ D.map_mem_orbitSubmodule hx)
    ⟨a, D.self_mem_orbitSubmodule a⟩ : A)

private lemma lfSemisimplePartFun_eq_restrict {D : Derivation K A A} (hD : D.IsLocallyFinite)
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, D x ∈ V) {a : A} (ha : a ∈ V) :
    lfSemisimplePartFun D hD a =
      (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hV) ⟨a, ha⟩ : A) := by
  have : Module.Finite K (D.orbitSubmodule a) := hD a
  exact restrict_semisimplePart_eq_of_mem _ hV (D.self_mem_orbitSubmodule a) ha

/-- The canonical semisimple component `D_s` of a locally finite derivation `D` over a perfect
field `K`. -/
noncomputable def lfSemisimplePart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    Derivation K A A where
  toFun := lfSemisimplePartFun D hD
  map_add' a b := by
    let V := D.orbitSubmodule a ⊔ D.orbitSubmodule b
    have : Module.Finite K (D.orbitSubmodule a) := hD a
    have : Module.Finite K (D.orbitSubmodule b) := hD b
    have hV : ∀ x ∈ V, D x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (D.map_mem_orbitSubmodule hu))
        (Submodule.mem_sup_right (D.map_mem_orbitSubmodule hv))
    have ha : a ∈ V := Submodule.mem_sup_left (D.self_mem_orbitSubmodule a)
    have hb : b ∈ V := Submodule.mem_sup_right (D.self_mem_orbitSubmodule b)
    have hab : a + b ∈ V := Submodule.add_mem _ ha hb
    rw [lfSemisimplePartFun_eq_restrict hD hV ha, lfSemisimplePartFun_eq_restrict hD hV hb,
      lfSemisimplePartFun_eq_restrict hD hV hab, ← Submodule.coe_add, ← map_add]
    rfl
  map_smul' c a := by
    have : Module.Finite K (D.orbitSubmodule a) := hD a
    have hV : ∀ x ∈ D.orbitSubmodule a, D x ∈ D.orbitSubmodule a := fun _ hx ↦
      D.map_mem_orbitSubmodule hx
    have ha : a ∈ D.orbitSubmodule a := D.self_mem_orbitSubmodule a
    have hca : c • a ∈ D.orbitSubmodule a := Submodule.smul_mem _ c ha
    rw [lfSemisimplePartFun_eq_restrict hD hV ha, lfSemisimplePartFun_eq_restrict hD hV hca,
      RingHom.id_apply, ← Submodule.coe_smul, ← LinearMap.map_smul]
    rfl
  map_one_eq_zero' := by
    let V : Submodule K A := K ∙ 1
    have hV : ∀ x ∈ V, D x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      have hc : D (c • (1 : A)) = 0 := by
        rw [D.map_smul, D.map_one_eq_zero, smul_zero]
      rw [hc]; exact Submodule.zero_mem _
    change lfSemisimplePartFun D hD 1 = 0
    rw [lfSemisimplePartFun_eq_restrict hD hV (Submodule.mem_span_singleton_self 1)]
    have hzero : D.toLinearMap.restrict hV = 0 := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      apply Subtype.ext
      change D (c • 1) = 0
      rw [D.map_smul, D.map_one_eq_zero, smul_zero]
    rw [hzero, PaperLib.Module.End.semisimplePart_zero, LinearMap.zero_apply, Submodule.coe_zero]
  leibniz' a b := by
    let V := D.orbitSubmodule a
    let W := D.orbitSubmodule b
    have : Module.Finite K V := hD a
    have : Module.Finite K W := hD b
    have hV : ∀ x ∈ V, D x ∈ V := fun _ hx ↦ D.map_mem_orbitSubmodule hx
    have hW : ∀ x ∈ W, D x ∈ W := fun _ hx ↦ D.map_mem_orbitSubmodule hx
    let m : V ⊗[K] W →ₗ[K] A :=
      TensorProduct.lift
        { toFun := fun v ↦
            { toFun := fun w ↦ v.val * w.val
              map_add' := fun _ _ ↦ by simp [mul_add]
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp [add_mul]
          map_smul' := fun _ _ ↦ by ext; simp }
    let U : Submodule K A := LinearMap.range m
    have : Module.Finite K U := Module.Finite.range m
    have hU : ∀ x ∈ U, D x ∈ U := fun x hx ↦ by
      rcases hx with ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul v w =>
        refine ⟨⟨D v.val, hV v.val v.property⟩ ⊗ₜ[K] w + v ⊗ₜ[K] ⟨D w.val, hW w.val w.property⟩, ?_⟩
        simp [m, D.leibniz, smul_eq_mul, add_comm, mul_comm]
      | add _ _ hz₁ hz₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hz₁ hz₂
    let m' : V ⊗[K] W →ₗ[K] U := m.rangeRestrict
    have hinter :
        m' ∘ₗ PaperLib.Module.End.kroneckerSum (D.toLinearMap.restrict hV)
          (D.toLinearMap.restrict hW) =
          (D.toLinearMap.restrict hU) ∘ₗ m' :=
      TensorProduct.ext' fun v w ↦ Subtype.ext (by
        simp [m', m, D.leibniz, smul_eq_mul, add_comm, mul_comm])
    have hcomp := LinearMap.congr_fun
      (PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq hinter)
      (⟨a, D.self_mem_orbitSubmodule a⟩ ⊗ₜ[K] ⟨b, D.self_mem_orbitSubmodule b⟩)
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      PaperLib.Module.End.semisimplePart_kroneckerSum,
      PaperLib.Module.End.kroneckerSum_tmul, map_add] at hcomp
    have hval := congrArg Subtype.val hcomp
    have hab : a * b ∈ U :=
      ⟨⟨a, D.self_mem_orbitSubmodule a⟩ ⊗ₜ[K] ⟨b, D.self_mem_orbitSubmodule b⟩, rfl⟩
    have hm3 : (m' (⟨a, D.self_mem_orbitSubmodule a⟩ ⊗ₜ[K]
        ⟨b, D.self_mem_orbitSubmodule b⟩) : U) = ⟨a * b, hab⟩ := Subtype.ext rfl
    rw [hm3] at hval
    have ha' : (m' ((PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hV)
        ⟨a, D.self_mem_orbitSubmodule a⟩) ⊗ₜ[K] ⟨b, D.self_mem_orbitSubmodule b⟩) : A) =
        lfSemisimplePartFun D hD a * b := by
      rw [lfSemisimplePartFun_eq_restrict hD hV (D.self_mem_orbitSubmodule a)]
      rfl
    have hb' : (m' (⟨a, D.self_mem_orbitSubmodule a⟩ ⊗ₜ[K]
        (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hW)
          ⟨b, D.self_mem_orbitSubmodule b⟩)) : A) =
        a * lfSemisimplePartFun D hD b := by
      rw [lfSemisimplePartFun_eq_restrict hD hW (D.self_mem_orbitSubmodule b)]
      rfl
    rw [Submodule.coe_add, ha', hb', ← lfSemisimplePartFun_eq_restrict hD hU hab] at hval
    change lfSemisimplePartFun D hD (a * b) =
      a • lfSemisimplePartFun D hD b + b • lfSemisimplePartFun D hD a
    rw [← hval, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]

/-- The canonical locally nilpotent component `D_n := D - D_s` of a locally finite derivation `D`
over a perfect field `K`. -/
noncomputable def lfNilpotentPart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    Derivation K A A :=
  D - D.lfSemisimplePart hD

@[simp, grind =]
theorem lfSemisimplePart_add_lfNilpotentPart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    D.lfSemisimplePart hD + D.lfNilpotentPart hD = D :=
  add_sub_cancel _ _

@[simp, grind =]
theorem lfNilpotentPart_add_lfSemisimplePart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    D.lfNilpotentPart hD + D.lfSemisimplePart hD = D :=
  sub_add_cancel _ _

/-- On any finite-dimensional `D`-stable subspace `V`, `D.lfSemisimplePart hD` restricts to the
canonical finite-dimensional semisimple part of `D|_V`. -/
theorem lfSemisimplePart_apply_eq_restrict {D : Derivation K A A} (hD : D.IsLocallyFinite)
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, D x ∈ V) {a : A} (ha : a ∈ V) :
    D.lfSemisimplePart hD a =
      (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hV) ⟨a, ha⟩ : A) :=
  lfSemisimplePartFun_eq_restrict hD hV ha

/-- On any finite-dimensional `D`-stable subspace `V`, `D.lfNilpotentPart hD` restricts to the
canonical finite-dimensional nilpotent part of `D|_V`. -/
theorem lfNilpotentPart_apply_eq_restrict {D : Derivation K A A} (hD : D.IsLocallyFinite)
    {V : Submodule K A} [Module.Finite K V] (hV : ∀ x ∈ V, D x ∈ V) {a : A} (ha : a ∈ V) :
    D.lfNilpotentPart hD a =
      (PaperLib.Module.End.nilpotentPart (D.toLinearMap.restrict hV) ⟨a, ha⟩ : A) := by
  change D a - D.lfSemisimplePart hD a = _
  rw [lfSemisimplePart_apply_eq_restrict hD hV ha,
    ← PaperLib.Module.End.sub_semisimplePart_eq_nilpotentPart]
  rfl

/-- `D.lfNilpotentPart hD` is locally nilpotent. -/
theorem isLocallyNilpotent_lfNilpotentPart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    (D.lfNilpotentPart hD).IsLocallyNilpotent := by
  intro a
  have : Module.Finite K (D.orbitSubmodule a) := hD a
  let hV : ∀ x ∈ D.orbitSubmodule a, D x ∈ D.orbitSubmodule a := fun _ hx ↦
    D.map_mem_orbitSubmodule hx
  obtain ⟨k, hk⟩ := PaperLib.Module.End.isNilpotent_nilpotentPart (D.toLinearMap.restrict hV)
  refine ⟨k, ?_⟩
  have hpow : ∀ m : ℕ, ∀ x : A, (hx : x ∈ D.orbitSubmodule a) →
      (⇑(D.lfNilpotentPart hD))^[m] x =
        ((PaperLib.Module.End.nilpotentPart (D.toLinearMap.restrict hV) ^ m)
          ⟨x, hx⟩ : A) := fun m ↦ by
    induction m with
    | zero => intro x hx; rfl
    | succ m ih =>
      intro x hx
      rw [Function.iterate_succ_apply', ih x hx, pow_succ', mul_apply_eq_comp]
      exact lfNilpotentPart_apply_eq_restrict hD hV (Submodule.coe_mem _)
  rw [hpow k a (D.self_mem_orbitSubmodule a), hk, LinearMap.zero_apply, Submodule.coe_zero]

/-- `D.lfSemisimplePart hD` is locally semisimple over any perfect field `K`. -/
theorem isLocallySemisimple_lfSemisimplePart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    (D.lfSemisimplePart hD).IsLocallySemisimple := by
  have hLF : (D.lfSemisimplePart hD).IsLocallyFinite := fun a ↦ by
    have : Module.Finite K (D.orbitSubmodule a) := hD a
    have hV : ∀ x ∈ D.orbitSubmodule a, D.lfSemisimplePart hD x ∈ D.orbitSubmodule a :=
      fun x hx ↦ by
        rw [lfSemisimplePart_apply_eq_restrict hD (fun _ hy ↦ D.map_mem_orbitSubmodule hy) hx]
        exact Submodule.coe_mem _
    exact Module.End.finite_orbitSubmodule_of_mem_stable hV (D.self_mem_orbitSubmodule a)
  refine ⟨hLF, fun V _ hV ↦ ?_⟩
  obtain ⟨W, _, hVW, hW⟩ := Module.End.exists_finite_stable_sup D.toLinearMap hD V
  have hW_ss : Module.End.IsSemisimple
      (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hW)) :=
    PaperLib.Module.End.isSemisimple_semisimplePart _
  have hV_W : ∀ x ∈ (V.comap W.subtype),
      PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hW) x ∈ V.comap W.subtype := by
    intro ⟨x, hxW⟩ hxV
    rw [Submodule.mem_comap] at hxV ⊢
    change (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hW) ⟨x, hxW⟩ : A) ∈ V
    rw [← lfSemisimplePart_apply_eq_restrict hD hW hxW]
    exact hV x hxV
  have hrest := hW_ss.restrict hV_W
  let fMap : V →ₗ[K] (V.comap W.subtype : Submodule K W) :=
    { toFun := fun v ↦ ⟨⟨v.val, hVW v.property⟩, v.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : V ≃ₗ[K] (V.comap W.subtype : Submodule K W) :=
    LinearEquiv.ofBijective fMap
      ⟨fun _ _ h ↦ Subtype.ext (congrArg (fun z ↦ z.val.val) h),
       fun ⟨⟨y, _⟩, hy⟩ ↦ ⟨⟨y, hy⟩, rfl⟩⟩
  refine (e.isSemisimple_iff _ _ ?_).mpr hrest
  apply LinearMap.ext
  rintro ⟨v, hv⟩
  apply Subtype.ext
  apply Subtype.ext
  change D.lfSemisimplePart hD v =
    (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hW) ⟨v, hVW hv⟩ : A)
  exact lfSemisimplePart_apply_eq_restrict hD hW (hVW hv)

/-- Over an algebraically closed field `K`, `D.lfSemisimplePart hD` is globally semisimple. -/
theorem isSemisimple_lfSemisimplePart_of_isAlgClosed [IsAlgClosed K]
    (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    (D.lfSemisimplePart hD).IsSemisimple :=
  (isLocallySemisimple_iff_isSemisimple _).mp (isLocallySemisimple_lfSemisimplePart D hD)

/-- `D.lfSemisimplePart hD` and `D.lfNilpotentPart hD` commute in the derivation Lie algebra. -/
theorem lie_lfSemisimplePart_lfNilpotentPart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    ⁅D.lfSemisimplePart hD, D.lfNilpotentPart hD⁆ = 0 := by
  ext a
  rw [commutator_apply, zero_apply, sub_eq_zero]
  have : Module.Finite K (D.orbitSubmodule a) := hD a
  let hV : ∀ x ∈ D.orbitSubmodule a, D x ∈ D.orbitSubmodule a := fun _ hx ↦
    D.map_mem_orbitSubmodule hx
  have ha := D.self_mem_orbitSubmodule a
  have hna : D.lfNilpotentPart hD a ∈ D.orbitSubmodule a := by
    rw [lfNilpotentPart_apply_eq_restrict hD hV ha]; exact Submodule.coe_mem _
  have hsa : D.lfSemisimplePart hD a ∈ D.orbitSubmodule a := by
    rw [lfSemisimplePart_apply_eq_restrict hD hV ha]; exact Submodule.coe_mem _
  rw [lfSemisimplePart_apply_eq_restrict hD hV hna, lfNilpotentPart_apply_eq_restrict hD hV hsa]
  have hsub1 : (⟨D.lfNilpotentPart hD a, hna⟩ : D.orbitSubmodule a) =
      PaperLib.Module.End.nilpotentPart (D.toLinearMap.restrict hV) ⟨a, ha⟩ :=
    Subtype.ext (lfNilpotentPart_apply_eq_restrict hD hV ha)
  have hsub2 : (⟨D.lfSemisimplePart hD a, hsa⟩ : D.orbitSubmodule a) =
      PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hV) ⟨a, ha⟩ :=
    Subtype.ext (lfSemisimplePart_apply_eq_restrict hD hV ha)
  rw [hsub1, hsub2]
  exact congrArg Subtype.val (LinearMap.congr_fun
    (PaperLib.Module.End.commute_nilpotentPart_semisimplePart (D.toLinearMap.restrict hV)).symm.eq
    ⟨a, ha⟩)

theorem lie_self_lfSemisimplePart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    ⁅D, D.lfSemisimplePart hD⁆ = 0 := by
  conv_lhs => arg 1; rw [← lfSemisimplePart_add_lfNilpotentPart D hD]
  rw [add_lie, lie_self, zero_add, ← neg_eq_zero, ← lie_skew, neg_neg]
  exact lie_lfSemisimplePart_lfNilpotentPart D hD

theorem lie_self_lfNilpotentPart (D : Derivation K A A) (hD : D.IsLocallyFinite) :
    ⁅D, D.lfNilpotentPart hD⁆ = 0 := by
  conv_lhs => arg 1; rw [← lfSemisimplePart_add_lfNilpotentPart D hD]
  rw [add_lie, lie_self, add_zero]
  exact lie_lfSemisimplePart_lfNilpotentPart D hD

/-- Uniqueness of the additive Jordan–Chevalley decomposition for locally finite derivations. -/
theorem eq_lfSemisimplePart_and_lfNilpotentPart {D S N : Derivation K A A}
    (hD : D.IsLocallyFinite) (hsum : S + N = D)
    (hS : S.IsLocallySemisimple) (hN : N.IsLocallyNilpotent) (hSN : ⁅S, N⁆ = 0) :
    S = D.lfSemisimplePart hD ∧ N = D.lfNilpotentPart hD := by
  have hSS : S = D.lfSemisimplePart hD := by
    ext a
    have hcomm : ∀ x : A, S.toLinearMap (N.toLinearMap x) = N.toLinearMap (S.toLinearMap x) :=
      fun x ↦ by
        have h := congrFun (congrArg DFunLike.coe hSN) x
        simpa [commutator_apply, sub_eq_zero] using h
    have hNg : ∀ b : A, ∃ n : ℕ, (N.toLinearMap ^ n) b = 0 := fun b ↦ by
      obtain ⟨n, hn⟩ := hN b
      exact ⟨n, by rwa [_root_.pow_apply_eq_iterate]⟩
    obtain ⟨W, _, haW, hSW, hNW⟩ :=
      Module.End.exists_joint_stable_finite_submodule hS.1 hNg hcomm a
    have hDW : ∀ x ∈ W, D x ∈ W := fun x hx ↦ by
      rw [← hsum]; exact Submodule.add_mem _ (hSW x hx) (hNW x hx)
    have hNil : IsNilpotent (N.toLinearMap.restrict hNW) :=
      Module.End.isNilpotent_restrict_of_forall_pow_eq_zero hNW hNg
    have hSSW : Module.End.IsSemisimple (S.toLinearMap.restrict hSW) := hS.2 W hSW
    have hC : Commute (N.toLinearMap.restrict hNW) (S.toLinearMap.restrict hSW) :=
      LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (hcomm x).symm
    have hEq : D.toLinearMap.restrict hDW =
        N.toLinearMap.restrict hNW + S.toLinearMap.restrict hSW := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      apply Subtype.ext
      change D x = N x + S x
      rw [← hsum]
      exact add_comm _ _
    have hjd : PaperLib.Module.End.IsAdditiveJordanDecomposition (D.toLinearMap.restrict hDW)
        (N.toLinearMap.restrict hNW) (S.toLinearMap.restrict hSW) :=
      ⟨hNil, hSSW, hC, hEq⟩
    rw [lfSemisimplePart_apply_eq_restrict hD hDW haW, hjd.semisimplePart_eq]
    rfl
  refine ⟨hSS, ?_⟩
  have hN_eq : D - D.lfSemisimplePart hD = N := by
    conv_lhs => arg 1; rw [← hsum]
    rw [← hSS, add_sub_cancel_left]
  exact hN_eq.symm

theorem eq_lfSemisimplePart_and_lfNilpotentPart_of_isSemisimple {D S N : Derivation K A A}
    (hD : D.IsLocallyFinite) (hsum : S + N = D)
    (hS : S.IsSemisimple) (hN : N.IsLocallyNilpotent) (hSN : ⁅S, N⁆ = 0) :
    S = D.lfSemisimplePart hD ∧ N = D.lfNilpotentPart hD :=
  eq_lfSemisimplePart_and_lfNilpotentPart hD hsum hS.isLocallySemisimple hN hSN

/-- Any linear endomorphism commuting with `D` commutes with `D.lfSemisimplePart` and
`D.lfNilpotentPart`. -/
theorem commutes_lfSemisimplePart_and_lfNilpotentPart {D : Derivation K A A}
    (hD : D.IsLocallyFinite) {f : Module.End K A} (hf : f ∘ₗ D.toLinearMap = D.toLinearMap ∘ₗ f) :
    f ∘ₗ (D.lfSemisimplePart hD).toLinearMap = (D.lfSemisimplePart hD).toLinearMap ∘ₗ f ∧
      f ∘ₗ (D.lfNilpotentPart hD).toLinearMap = (D.lfNilpotentPart hD).toLinearMap ∘ₗ f := by
  have hf_ss : f ∘ₗ (D.lfSemisimplePart hD).toLinearMap =
      (D.lfSemisimplePart hD).toLinearMap ∘ₗ f := by
    ext a
    have hfa : ∀ b : A, f (D b) = D (f b) := fun b ↦ LinearMap.congr_fun hf b
    let V := D.orbitSubmodule a
    let W := D.orbitSubmodule (f a)
    have : Module.Finite K V := hD a
    have : Module.Finite K W := hD (f a)
    have hV : ∀ x ∈ V, D x ∈ V := fun _ hx ↦ D.map_mem_orbitSubmodule hx
    have hW : ∀ x ∈ W, D x ∈ W := fun _ hx ↦ D.map_mem_orbitSubmodule hx
    have hf_mem : ∀ x ∈ V, f x ∈ W := fun x hx ↦ by
      dsimp only [V] at hx
      rw [orbitSubmodule_def] at hx
      refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ by
        rw [map_add]; exact Submodule.add_mem _ hu hv) (fun r _ _ hu ↦ by
        rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r hu) hx
      rintro _ ⟨n, rfl⟩
      dsimp only
      have hcomm : f ((⇑D)^[n] a) = (⇑D)^[n] (f a) := Function.Semiconj.iterate_right hfa n a
      rw [hcomm]; exact D.iterate_mem_orbitSubmodule (f a) n
    let fVW : V →ₗ[K] W :=
        LinearMap.codRestrict W (f.comp V.subtype) fun c ↦ hf_mem c.val c.property
    have hinter : fVW ∘ₗ (D.toLinearMap.restrict hV) = (D.toLinearMap.restrict hW) ∘ₗ fVW :=
      LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (hfa x)
    have hcomp := congrArg Subtype.val (LinearMap.congr_fun
      (PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq hinter)
      ⟨a, D.self_mem_orbitSubmodule a⟩)
    change f (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hV)
        ⟨a, D.self_mem_orbitSubmodule a⟩ : A) =
      (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hW)
        ⟨f a, D.self_mem_orbitSubmodule (f a)⟩ : A) at hcomp
    rw [← lfSemisimplePart_apply_eq_restrict hD hV (D.self_mem_orbitSubmodule a),
      ← lfSemisimplePart_apply_eq_restrict hD hW (D.self_mem_orbitSubmodule (f a))] at hcomp
    exact hcomp
  refine ⟨hf_ss, ?_⟩
  have hnil : (D.lfNilpotentPart hD).toLinearMap =
      D.toLinearMap - (D.lfSemisimplePart hD).toLinearMap := rfl
  rw [hnil, LinearMap.comp_sub, LinearMap.sub_comp, hf, hf_ss]

theorem isotropySubgroup_le_isotropySubgroup_lfSemisimplePart (D : Derivation K A A)
    (hD : D.IsLocallyFinite) :
    D.isotropySubgroup ≤ (D.lfSemisimplePart hD).isotropySubgroup := fun φ hφ ↦ by
  rw [mem_isotropySubgroup_iff_comp] at hφ ⊢
  exact (commutes_lfSemisimplePart_and_lfNilpotentPart hD hφ).1

theorem isotropySubgroup_le_isotropySubgroup_lfNilpotentPart (D : Derivation K A A)
    (hD : D.IsLocallyFinite) :
    D.isotropySubgroup ≤ (D.lfNilpotentPart hD).isotropySubgroup := fun φ hφ ↦ by
  rw [mem_isotropySubgroup_iff_comp] at hφ ⊢
  exact (commutes_lfSemisimplePart_and_lfNilpotentPart hD hφ).2

/-- Conjugation equivariance of the additive Jordan–Chevalley decomposition. -/
theorem lfSemisimplePart_conjAlgEquiv (D : Derivation K A A) (hD : D.IsLocallyFinite)
    (σ : A ≃ₐ[K] A) :
    (D.conjAlgEquiv σ).lfSemisimplePart (hD.conjAlgEquiv σ) =
      (D.lfSemisimplePart hD).conjAlgEquiv σ := by
  ext a
  have hV : ∀ x ∈ D.orbitSubmodule (σ.symm a), D x ∈ D.orbitSubmodule (σ.symm a) := fun _ hx ↦
    D.map_mem_orbitSubmodule hx
  have hW : ∀ x ∈ (D.conjAlgEquiv σ).orbitSubmodule a,
      (D.conjAlgEquiv σ) x ∈ (D.conjAlgEquiv σ).orbitSubmodule a := fun _ hx ↦
    (D.conjAlgEquiv σ).map_mem_orbitSubmodule hx
  have : Module.Finite K (D.orbitSubmodule (σ.symm a)) := hD (σ.symm a)
  have : Module.Finite K ((D.conjAlgEquiv σ).orbitSubmodule a) := (hD.conjAlgEquiv σ) a
  have heq : a = σ (σ.symm a) := (σ.apply_symm_apply a).symm
  let e : D.orbitSubmodule (σ.symm a) ≃ₗ[K] (D.conjAlgEquiv σ).orbitSubmodule a :=
    LinearEquiv.ofLinearMap
      (LinearMap.codRestrict _
        (σ.toLinearEquiv.toLinearMap.comp (D.orbitSubmodule (σ.symm a)).subtype)
        fun x ↦ by
          have hx := (D.orbitSubmoduleAlgEquiv σ (σ.symm a) x).property
          change σ x.val ∈ (D.conjAlgEquiv σ).orbitSubmodule (σ (σ.symm a)) at hx
          rwa [σ.apply_symm_apply] at hx)
      (LinearMap.codRestrict _
        (σ.symm.toLinearEquiv.toLinearMap.comp ((D.conjAlgEquiv σ).orbitSubmodule a).subtype)
        fun x ↦ by
          have hx_mem : x.val ∈ (D.conjAlgEquiv σ).orbitSubmodule (σ (σ.symm a)) := by
            rw [σ.apply_symm_apply]; exact x.property
          let y := (D.orbitSubmoduleAlgEquiv σ (σ.symm a)).symm ⟨x.val, hx_mem⟩
          have hcoe : y.val = σ.symm x.val := σ.injective (by
            have h1 := congrArg Subtype.val
              ((D.orbitSubmoduleAlgEquiv σ (σ.symm a)).apply_symm_apply ⟨x.val, hx_mem⟩)
            exact h1.trans (σ.apply_symm_apply x.val).symm)
          change σ.symm x.val ∈ D.orbitSubmodule (σ.symm a)
          rw [← hcoe]
          exact y.property)
      (LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (σ.apply_symm_apply x))
      (LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (σ.symm_apply_apply x))
  have hinter : e.toLinearMap ∘ₗ (D.toLinearMap.restrict hV) =
      ((D.conjAlgEquiv σ).toLinearMap.restrict hW) ∘ₗ e.toLinearMap :=
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (by
      change σ (D x) = (D.conjAlgEquiv σ) (σ x)
      rw [conjAlgEquiv_apply, σ.symm_apply_apply])
  have hcomp := congrArg Subtype.val (LinearMap.congr_fun
    (PaperLib.Module.End.comp_semisimplePart_eq_of_comp_eq hinter)
    ⟨σ.symm a, D.self_mem_orbitSubmodule (σ.symm a)⟩)
  change σ (PaperLib.Module.End.semisimplePart (D.toLinearMap.restrict hV)
      ⟨σ.symm a, D.self_mem_orbitSubmodule (σ.symm a)⟩ : A) =
    (PaperLib.Module.End.semisimplePart ((D.conjAlgEquiv σ).toLinearMap.restrict hW)
      ⟨σ (σ.symm a), heq ▸ (D.conjAlgEquiv σ).self_mem_orbitSubmodule a⟩ : A) at hcomp
  rw [← lfSemisimplePart_apply_eq_restrict hD hV (D.self_mem_orbitSubmodule (σ.symm a))] at hcomp
  have hr : (PaperLib.Module.End.semisimplePart ((D.conjAlgEquiv σ).toLinearMap.restrict hW)
      ⟨σ (σ.symm a), heq ▸ (D.conjAlgEquiv σ).self_mem_orbitSubmodule a⟩ : A) =
      (D.conjAlgEquiv σ).lfSemisimplePart (hD.conjAlgEquiv σ) a := by
    have hpair : (⟨σ (σ.symm a), heq ▸ (D.conjAlgEquiv σ).self_mem_orbitSubmodule a⟩ :
        (D.conjAlgEquiv σ).orbitSubmodule a) =
        ⟨a, (D.conjAlgEquiv σ).self_mem_orbitSubmodule a⟩ := Subtype.ext (σ.apply_symm_apply a)
    rw [hpair, ← lfSemisimplePart_apply_eq_restrict (hD.conjAlgEquiv σ) hW
      ((D.conjAlgEquiv σ).self_mem_orbitSubmodule a)]
  rw [hr] at hcomp
  rw [conjAlgEquiv_apply, hcomp]

theorem lfNilpotentPart_conjAlgEquiv (D : Derivation K A A) (hD : D.IsLocallyFinite)
    (σ : A ≃ₐ[K] A) :
    (D.conjAlgEquiv σ).lfNilpotentPart (hD.conjAlgEquiv σ) =
      (D.lfNilpotentPart hD).conjAlgEquiv σ := by
  ext a
  rw [lfNilpotentPart, lfNilpotentPart, conjAlgEquiv_apply, sub_apply, sub_apply,
    lfSemisimplePart_conjAlgEquiv D hD σ, map_sub, conjAlgEquiv_apply, conjAlgEquiv_apply]

theorem lfSemisimplePart_eq_zero_of_isLocallyNilpotent {D : Derivation K A A}
    (hD : D.IsLocallyNilpotent) :
    D.lfSemisimplePart hD.isLocallyFinite = 0 := by
  ext a
  have hV : ∀ x ∈ D.orbitSubmodule a, D x ∈ D.orbitSubmodule a := fun _ hx ↦
    D.map_mem_orbitSubmodule hx
  have : Module.Finite K (D.orbitSubmodule a) := hD.isLocallyFinite a
  have hnil : IsNilpotent (D.toLinearMap.restrict hV) :=
    Module.End.isNilpotent_restrict_of_forall_pow_eq_zero hV fun b ↦ by
      obtain ⟨n, hn⟩ := hD b; exact ⟨n, by rwa [_root_.pow_apply_eq_iterate]⟩
  rw [lfSemisimplePart_apply_eq_restrict hD.isLocallyFinite hV (D.self_mem_orbitSubmodule a),
    PaperLib.Module.End.semisimplePart_eq_zero_of_isNilpotent hnil, LinearMap.zero_apply,
    Submodule.coe_zero, zero_apply]

theorem lfNilpotentPart_eq_self_of_isLocallyNilpotent {D : Derivation K A A}
    (hD : D.IsLocallyNilpotent) :
    D.lfNilpotentPart hD.isLocallyFinite = D := by
  rw [lfNilpotentPart, lfSemisimplePart_eq_zero_of_isLocallyNilpotent hD, sub_zero]

theorem lfSemisimplePart_eq_self_of_isLocallySemisimple {D : Derivation K A A}
    (hD : D.IsLocallySemisimple) :
    D.lfSemisimplePart hD.1 = D := by
  ext a
  have hV : ∀ x ∈ D.orbitSubmodule a, D x ∈ D.orbitSubmodule a := fun _ hx ↦
    D.map_mem_orbitSubmodule hx
  have : Module.Finite K (D.orbitSubmodule a) := hD.1 a
  rw [lfSemisimplePart_apply_eq_restrict hD.1 hV (D.self_mem_orbitSubmodule a),
    PaperLib.Module.End.semisimplePart_eq_self_of_isSemisimple (hD.2 _ hV)]
  rfl

theorem lfNilpotentPart_eq_zero_of_isLocallySemisimple {D : Derivation K A A}
    (hD : D.IsLocallySemisimple) :
    D.lfNilpotentPart hD.1 = 0 := by
  rw [lfNilpotentPart, lfSemisimplePart_eq_self_of_isLocallySemisimple hD, sub_self]

end AdditiveJordan

end Derivation

/-! ### 3. Non-vacuity witness on `ℚ[X_0, X_1]` -/

namespace MvPolynomial

/-- Non-vacuity witness: on `ℚ[X_0, X_1]`, `X_0 ∂_0 + ∂_1` is locally finite with nonzero
semisimple part `X_0 ∂_0` and nonzero locally nilpotent part `∂_1`. -/
theorem lfSemisimplePart_and_lfNilpotentPart_witness :
    let D : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
      (X 0 : MvPolynomial (Fin 2) ℚ) • pderiv 0 + pderiv 1
    let Ds : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) :=
      (X 0 : MvPolynomial (Fin 2) ℚ) • pderiv 0
    let Dn : Derivation ℚ (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ) := pderiv 1
    ∃ hD : D.IsLocallyFinite, D.lfSemisimplePart hD = Ds ∧ D.lfNilpotentPart hD = Dn ∧
      Ds ≠ 0 ∧ Dn ≠ 0 := by
  intro D Ds Dn
  have hDs_ss : Ds.IsSemisimple := by
    refine Derivation.isSemisimple_of_adjoin_eq_top
      (s := Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ))
      (MvPolynomial.adjoin_range_X (R := ℚ) (σ := Fin 2)) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine Submodule.mem_iSup_of_mem (1 : ℚ) ?_
      rw [Module.End.mem_eigenspace_iff]
      simp [Ds]
    · refine Submodule.mem_iSup_of_mem (0 : ℚ) ?_
      rw [Module.End.mem_eigenspace_iff]
      simp [Ds]
  have hDn_nil : Dn.IsLocallyNilpotent := Derivation.isLocallyNilpotent_pderiv ℚ 1
  have hcomm : ⁅Ds, Dn⁆ = 0 := by
    refine MvPolynomial.derivation_ext fun i ↦ ?_
    fin_cases i <;> simp [Derivation.commutator_apply, Ds, Dn]
  have hD : D.IsLocallyFinite :=
    hDs_ss.isLocallyFinite.add_of_commute hDn_nil.isLocallyFinite hcomm
  obtain ⟨hs, hn⟩ := Derivation.eq_lfSemisimplePart_and_lfNilpotentPart_of_isSemisimple
    hD rfl hDs_ss hDn_nil hcomm
  refine ⟨hD, hs.symm, hn.symm, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := DFunLike.congr_fun h (X 0)
    simp [Ds] at this
  · have := DFunLike.congr_fun h (X 1)
    simp [Dn] at this

end MvPolynomial
