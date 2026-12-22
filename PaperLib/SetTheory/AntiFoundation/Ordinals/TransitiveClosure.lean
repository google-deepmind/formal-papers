module

public import PaperLib.SetTheory.AntiFoundation.Ordinals.Omega

/-!
# Internal Transitive Closure in $\mathrm{ZFC}^-$ Models

This module constructs internal transitive closures $\mathrm{trcl}(x)$ in any first-order
model `(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory` via internal
$\omega$-recursion (valid even in $\omega$-nonstandard models):

* `trclSeq`, `trclSeq_spec`, `trclSeq_isFn`, `fnApp_trclSeq_zero`, `fnApp_trclSeq_succ`:
  the iterated-union $\omega$-sequence $h_x(\emptyset^V) = x$,
  $h_x(S^V(n)) = \bigcup^V h_x(n)$.
* `trcl`, `mem_trcl_iff`, `subset_trcl`, `isTransitiveSet_trcl`, `trcl_min_of_isTransitiveSet`,
  `trcl_eq_self_of_isTransitiveSet`, `trcl_trcl`, `trcl_emptySet`.
* `UniformFODef.eq_trcl`, `mem_trcl_iff_mem_or`, `trcl_eq_union`, and `trcl_singletonSet`.

## Main declarations

* `FirstOrder.Language.trclSeq`, `FirstOrder.Language.trcl`,
  `FirstOrder.Language.UniformFODef.eq_trcl`.
* `FirstOrder.Language.subset_trcl`, `FirstOrder.Language.isTransitiveSet_trcl`,
  `FirstOrder.Language.trcl_min_of_isTransitiveSet`, `FirstOrder.Language.mem_trcl_iff_mem_or`,
  `FirstOrder.Language.trcl_eq_union`, `FirstOrder.Language.trcl_singletonSet`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

section TransitiveClosure

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Unique specification of the iterated-union $\omega$-sequence `trclSeq hV x`. -/
theorem trclSeq_spec (x : V) :
    ∃! f : V, IsFn hV f ∧
      (∀ p : V, p ∈ₛ f → ∃ k y : V, k ∈ₛ omegaSet hV ∧ p = kuratowskiPair hV k y) ∧
      (∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, kuratowskiPair hV k y ∈ₛ f) ∧
      fnApp hV f (emptySet hV) = x ∧
      ∀ k : V, k ∈ₛ omegaSet hV → fnApp hV f (succSet hV k) = sUnionSet hV (fnApp hV f k) := by
  have hP : FODefOn V (fun xs : Fin 3 → V ↦ xs 2 = sUnionSet hV (xs 1)) :=
    FODefOn.eq_sUnionSet hV 2 1
  exact exists_omegaSeq_of_formula hV hP Fin.elim0 x fun _ _ y ↦ ⟨sUnionSet hV y, rfl, fun _ h ↦ h⟩

/-- The internal $\omega$-sequence $h_x$ with $h_x(\emptyset^V) = x$ and
$h_x(S^V(n)) = \bigcup^V h_x(n)$. -/
noncomputable def trclSeq (x : V) : V :=
  Classical.choose (trclSeq_spec hV x)

/-- Specification of `trclSeq hV x`. -/
theorem trclSeq_isFn (x : V) : IsFn hV (trclSeq hV x) :=
  (Classical.choose_spec (trclSeq_spec hV x)).1.1

/-- Initial value of `trclSeq hV x`. -/
@[simp]
theorem fnApp_trclSeq_zero (x : V) : fnApp hV (trclSeq hV x) (emptySet hV) = x :=
  (Classical.choose_spec (trclSeq_spec hV x)).1.2.2.2.1

/-- Step equation of `trclSeq hV x`. -/
theorem fnApp_trclSeq_succ (x : V) {k : V} (hk : k ∈ₛ omegaSet hV) :
    fnApp hV (trclSeq hV x) (succSet hV k) = sUnionSet hV (fnApp hV (trclSeq hV x) k) :=
  (Classical.choose_spec (trclSeq_spec hV x)).1.2.2.2.2 k hk

/-- Internal transitive closure $\mathrm{trcl}(x) := \bigcup^V \{h_x(n) \mid n \in_V \omega^V\}$
in `V ⊨ zfcMinusTheory`. -/
noncomputable def trcl (x : V) : V :=
  sUnionSet hV (FODefOn.imageSet hV (FODefOn.mem_kuratowskiPair hV 0 1 2)
    ![trclSeq hV x] (omegaSet hV)
    (fun k _ y₁ y₂ h1 h2 ↦ (trclSeq_isFn hV x).2 k y₁ y₂ h1 h2))

/-- Membership characterization for `trcl hV x`. -/
theorem mem_trcl_iff {x z : V} :
    z ∈ₛ trcl hV x ↔ ∃ n : V, n ∈ₛ omegaSet hV ∧ z ∈ₛ fnApp hV (trclSeq hV x) n := by
  rw [trcl, setMem_sUnionSet_iff]
  constructor
  · rintro ⟨y, hy, hzy⟩
    obtain ⟨n, hn, hny⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hy
    change kuratowskiPair hV n y ∈ₛ trclSeq hV x at hny
    exact ⟨n, hn, (fnApp_eq_of_mem hV (trclSeq_isFn hV x) hny) ▸ hzy⟩
  · rintro ⟨n, hn, hzn⟩
    obtain ⟨y, hy⟩ := (Classical.choose_spec (trclSeq_spec hV x)).1.2.2.1 n hn
    refine ⟨y, (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨n, hn, ?_⟩, ?_⟩
    · exact hy
    · rwa [← fnApp_eq_of_mem hV (trclSeq_isFn hV x) hy]

/-- Every element of `x` belongs to `trcl hV x`. -/
theorem subset_trcl (x : V) : ∀ z : V, z ∈ₛ x → z ∈ₛ trcl hV x := fun _ hz ↦
  (mem_trcl_iff hV).mpr ⟨emptySet hV, emptySet_mem_omegaSet hV,
    (fnApp_trclSeq_zero hV x).symm ▸ hz⟩

/-- `trcl hV x` is a transitive set in `V`. -/
theorem isTransitiveSet_trcl (x : V) : IsTransitiveSet (trcl hV x) :=
  (isTransitiveSet_iff).mpr fun y hy z hzy ↦ by
    obtain ⟨n, hn, hyn⟩ := (mem_trcl_iff hV).mp hy
    refine (mem_trcl_iff hV).mpr ⟨succSet hV n, succSet_mem_omegaSet hV hn, ?_⟩
    rw [fnApp_trclSeq_succ hV x hn, setMem_sUnionSet_iff]
    exact ⟨y, hyn, hzy⟩

/-- Minimality of `trcl hV x`: every transitive superset `t` of `x` contains `trcl hV x`. -/
theorem trcl_min_of_isTransitiveSet {x t : V} (ht : IsTransitiveSet t)
    (hxt : ∀ z : V, z ∈ₛ x → z ∈ₛ t) : ∀ z : V, z ∈ₛ trcl hV x → z ∈ₛ t := by
  have hP : FODefOn V (fun xs : Fin 3 → V ↦
      ∀ y z : V, kuratowskiPair hV (xs 2) y ∈ₛ xs 0 → z ∈ₛ y → z ∈ₛ xs 1) :=
    (FODefOn.all (FODefOn.all
      ((FODefOn.mem_kuratowskiPair hV 0 2 3).imp
        ((FODefOn.of_mem 4 3).imp (FODefOn.of_mem 4 1))))).congr fun _ ↦ Iff.rfl
  have h := omegaSet_induction₂ hV
    (fun s u k ↦ ∀ y z : V, kuratowskiPair hV k y ∈ₛ s → z ∈ₛ y → z ∈ₛ u) hP
    (trclSeq hV x) t
    (fun _ z hy hz ↦ hxt z ((fnApp_trclSeq_zero hV x) ▸
      (fnApp_eq_of_mem hV (trclSeq_isFn hV x) hy) ▸ hz))
    (fun k hk ih y _ hy hz ↦ by
      obtain ⟨w, hw⟩ := (Classical.choose_spec (trclSeq_spec hV x)).1.2.2.1 k hk
      have hy_eq : y = sUnionSet hV w := by
        rw [← fnApp_eq_of_mem hV (trclSeq_isFn hV x) hy, fnApp_trclSeq_succ hV x hk,
          fnApp_eq_of_mem hV (trclSeq_isFn hV x) hw]
      rw [hy_eq, setMem_sUnionSet_iff] at hz
      obtain ⟨u, huw, hzu⟩ := hz
      exact ht.mem_trans (ih w u hw huw) hzu)
  intro z hz
  obtain ⟨n, hn, hzn⟩ := (mem_trcl_iff hV).mp hz
  obtain ⟨y, hy⟩ := (Classical.choose_spec (trclSeq_spec hV x)).1.2.2.1 n hn
  exact h n hn y z hy ((fnApp_eq_of_mem hV (trclSeq_isFn hV x) hy).symm ▸ hzn)

/-- Any transitive set `x` equals `trcl hV x`. -/
theorem trcl_eq_self_of_isTransitiveSet {x : V} (hx : IsTransitiveSet x) : trcl hV x = x :=
  ext_of_model hV fun z ↦
    ⟨trcl_min_of_isTransitiveSet hV hx (fun _ h ↦ h) z, subset_trcl hV x z⟩

/-- Transitive closure is idempotent. -/
@[simp]
theorem trcl_trcl (x : V) : trcl hV (trcl hV x) = trcl hV x :=
  trcl_eq_self_of_isTransitiveSet hV (isTransitiveSet_trcl hV x)

/-- Transitive closure of `emptySet hV` is `emptySet hV`. -/
@[simp]
theorem trcl_emptySet : trcl hV (emptySet hV) = emptySet hV :=
  trcl_eq_self_of_isTransitiveSet hV (isTransitiveSet_emptySet hV)

end TransitiveClosure

/-- `xs t = trcl hV (xs x)` is `UniformFODef`. -/
theorem UniformFODef.eq_trcl {n : ℕ} (t x : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs t = trcl hV (xs x)) := by
  have h1 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦ IsFn hV (ys (Fin.last n))) :=
    UniformFODef.isFn (Fin.last n)
  have h2 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      ∀ p : V, p ∈ₛ ys (Fin.last n) →
        ∃ k y : V, k ∈ₛ omegaSet hV ∧ p = kuratowskiPair hV k y) :=
    (UniformFODef.bdAll (Fin.last n) (UniformFODef.ex (UniformFODef.ex
      ((UniformFODef.mem_omegaSet (Fin.last (n + 2)).castSucc).and
        (UniformFODef.eq_kuratowskiPair (Fin.last (n + 1)).castSucc.castSucc
          (Fin.last (n + 2)).castSucc (Fin.last (n + 3))))))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h3 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      ∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, kuratowskiPair hV k y ∈ₛ ys (Fin.last n)) :=
    (UniformFODef.all ((UniformFODef.mem_omegaSet (Fin.last (n + 1))).imp
      (UniformFODef.ex (UniformFODef.mem_kuratowskiPair (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc (Fin.last (n + 2)))))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h4 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      kuratowskiPair hV (emptySet hV) (ys x.castSucc) ∈ₛ ys (Fin.last n)) :=
    (UniformFODef.letUnique₁ (fun _ _ hV _ ↦ emptySet hV)
      (UniformFODef.eq_emptySet (Fin.last (n + 1)))
      (UniformFODef.mem_kuratowskiPair (Fin.last n).castSucc (Fin.last (n + 1))
        x.castSucc.castSucc)).congr fun _ _ _ _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h5 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      ∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, kuratowskiPair hV k y ∈ₛ ys (Fin.last n) ∧
        kuratowskiPair hV (succSet hV k) (sUnionSet hV y) ∈ₛ ys (Fin.last n)) :=
    (UniformFODef.all ((UniformFODef.mem_omegaSet (Fin.last (n + 1))).imp
      (UniformFODef.ex ((UniformFODef.mem_kuratowskiPair (Fin.last n).castSucc.castSucc
        (Fin.last (n + 1)).castSucc (Fin.last (n + 2))).and
        (UniformFODef.letUnique₁ (fun _ _ hV zs ↦ succSet hV (zs (Fin.last (n + 1)).castSucc))
          (UniformFODef.eq_succSet (Fin.last (n + 3)) (Fin.last (n + 1)).castSucc.castSucc)
          (UniformFODef.letUnique₁ (fun _ _ hV zs ↦ sUnionSet hV (zs (Fin.last (n + 2)).castSucc))
            (UniformFODef.eq_sUnionSet (Fin.last (n + 4)) (Fin.last (n + 2)).castSucc.castSucc)
            (UniformFODef.mem_kuratowskiPair (Fin.last n).castSucc.castSucc.castSucc.castSucc
              (Fin.last (n + 3)).castSucc (Fin.last (n + 4))))))))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h6 : UniformFODef (fun V _ hV (ys : Fin (n + 1) → V) ↦
      ∀ z : V, z ∈ₛ ys t.castSucc ↔ ∃ k : V, k ∈ₛ omegaSet hV ∧
        ∃ y : V, kuratowskiPair hV k y ∈ₛ ys (Fin.last n) ∧ z ∈ₛ y) :=
    (UniformFODef.all ((UniformFODef.of_mem (Fin.last (n + 1)) t.castSucc.castSucc).iff
      (UniformFODef.ex ((UniformFODef.mem_omegaSet (Fin.last (n + 2))).and
        (UniformFODef.ex ((UniformFODef.mem_kuratowskiPair
          (Fin.last n).castSucc.castSucc.castSucc (Fin.last (n + 2)).castSucc
          (Fin.last (n + 3))).and
          (UniformFODef.of_mem (Fin.last (n + 1)).castSucc.castSucc (Fin.last (n + 3))))))))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  refine ((h1.and (h2.and (h3.and (h4.and (h5.and h6))))).ex).congr fun V _ hV xs ↦ ?_
  constructor
  · rintro ⟨h, hh1, hh2, hh3, hh4, hh5, hh6⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hh1 hh2 hh3 hh4 hh5 hh6
    have h0 : fnApp hV h (emptySet hV) = xs x := fnApp_eq_of_mem hV hh1 hh4
    have hstep : ∀ k : V, k ∈ₛ omegaSet hV →
        fnApp hV h (succSet hV k) = sUnionSet hV (fnApp hV h k) := by
      intro k hk
      obtain ⟨y, hy, hsy⟩ := hh5 k hk
      rw [fnApp_eq_of_mem hV hh1 hy, fnApp_eq_of_mem hV hh1 hsy]
    have heq : h = trclSeq hV (xs x) :=
      (trclSeq_spec hV (xs x)).unique ⟨hh1, hh2, hh3, h0, hstep⟩
        (Classical.choose_spec (trclSeq_spec hV (xs x))).1
    subst heq
    refine ext_of_model hV fun z ↦ (hh6 z).trans ?_
    rw [mem_trcl_iff]
    refine ⟨fun ⟨k, hk, y, hy, hzy⟩ ↦
        ⟨k, hk, (fnApp_eq_of_mem hV (trclSeq_isFn hV (xs x)) hy) ▸ hzy⟩,
      fun ⟨k, hk, hzk⟩ ↦ ?_⟩
    obtain ⟨y, hy⟩ := (Classical.choose_spec (trclSeq_spec hV (xs x))).1.2.2.1 k hk
    exact ⟨k, hk, y, hy, (fnApp_eq_of_mem hV (trclSeq_isFn hV (xs x)) hy).symm ▸ hzk⟩
  · intro ht
    have hspec := (Classical.choose_spec (trclSeq_spec hV (xs x))).1
    refine ⟨trclSeq hV (xs x), ?_⟩
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨hspec.1, hspec.2.1, hspec.2.2.1, ?_, fun k hk ↦ ?_, fun z ↦ ?_⟩
    · obtain ⟨y, hy⟩ := hspec.2.2.1 (emptySet hV) (emptySet_mem_omegaSet hV)
      rwa [← fnApp_eq_of_mem hV hspec.1 hy, hspec.2.2.2.1] at hy
    · obtain ⟨y, hy⟩ := hspec.2.2.1 k hk
      obtain ⟨z, hz⟩ := hspec.2.2.1 (succSet hV k) (succSet_mem_omegaSet hV hk)
      have hz_eq : z = sUnionSet hV y :=
        (fnApp_eq_of_mem hV hspec.1 hz).symm.trans
          ((hspec.2.2.2.2 k hk).trans
            (congrArg (sUnionSet hV) (fnApp_eq_of_mem hV hspec.1 hy)))
      exact ⟨y, hy, hz_eq ▸ hz⟩
    · rw [ht, mem_trcl_iff]
      refine ⟨fun hzk ↦ ?_, fun ⟨k, hk, y, hy, hzy⟩ ↦
        ⟨k, hk, (fnApp_eq_of_mem hV hspec.1 hy) ▸ hzy⟩⟩
      obtain ⟨k, hk, hzk⟩ := hzk
      obtain ⟨y, hy⟩ := hspec.2.2.1 k hk
      exact ⟨k, hk, y, hy, (fnApp_eq_of_mem hV hspec.1 hy).symm ▸ hzk⟩

section TransitiveClosureProps

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Recursive membership characterization of `trcl hV x`: `z ∈ₛ trcl hV x` iff `z ∈ₛ x` or
`z ∈ₛ trcl hV y` for some `y ∈ₛ x`. -/
theorem mem_trcl_iff_mem_or {x z : V} :
    z ∈ₛ trcl hV x ↔ z ∈ₛ x ∨ ∃ y : V, y ∈ₛ x ∧ z ∈ₛ trcl hV y := by
  have htr_sub : ∀ y : V, y ∈ₛ x → ∀ w : V, w ∈ₛ trcl hV y → w ∈ₛ trcl hV x := by
    intro y hyx
    refine trcl_min_of_isTransitiveSet hV (isTransitiveSet_trcl hV x) fun w hwy ↦ ?_
    exact (isTransitiveSet_trcl hV x).mem_trans (subset_trcl hV x y hyx) hwy
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · let t := unionSet hV x (sUnionSet hV (FODefOn.imageSet hV
      ((UniformFODef.eq_trcl 1 0).foDefOn V hV) ![] x fun _ _ _ _ h1 h2 ↦ h1.trans h2.symm))
    have ht_trans : IsTransitiveSet t := (isTransitiveSet_iff).mpr fun u hu v hvu ↦ by
      rw [setMem_unionSet_iff]
      rcases (setMem_unionSet_iff hV).mp hu with hux | huU
      · refine Or.inr ((setMem_sUnionSet_iff hV).mpr ⟨trcl hV u, ?_, subset_trcl hV u v hvu⟩)
        exact (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨u, hux, rfl⟩
      · obtain ⟨T, hT, huT⟩ := (setMem_sUnionSet_iff hV).mp huU
        obtain ⟨y, hyx, hyT⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hT
        change T = trcl hV y at hyT
        exact Or.inr ((setMem_sUnionSet_iff hV).mpr
          ⟨T, hT, hyT ▸ (isTransitiveSet_trcl hV y).mem_trans (hyT.symm ▸ huT) hvu⟩)
    have hzt := trcl_min_of_isTransitiveSet hV ht_trans
      (fun w hw ↦ (setMem_unionSet_iff hV).mpr (Or.inl hw)) z hz
    rcases (setMem_unionSet_iff hV).mp hzt with hzx | hzU
    · exact Or.inl hzx
    · obtain ⟨T, hT, hzT⟩ := (setMem_sUnionSet_iff hV).mp hzU
      obtain ⟨y, hyx, hyT⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hT
      change T = trcl hV y at hyT
      exact Or.inr ⟨y, hyx, hyT.symm ▸ hzT⟩
  · rcases hz with hzx | ⟨y, hyx, hzy⟩
    · exact subset_trcl hV x z hzx
    · exact htr_sub y hyx z hzy

/-- Recursive union identity for `trcl hV x`:
$\mathrm{trcl}(x) = x \cup^V \bigcup^V \{\mathrm{trcl}(y) \mid y \in_V x\}$. -/
theorem trcl_eq_union (x : V) :
    trcl hV x = unionSet hV x (sUnionSet hV (FODefOn.imageSet hV
      ((UniformFODef.eq_trcl 1 0).foDefOn V hV) ![] x
      (fun _ _ _ _ h1 h2 ↦ h1.trans h2.symm))) := by
  refine ext_of_model hV fun z ↦ (mem_trcl_iff_mem_or hV).trans ?_
  rw [setMem_unionSet_iff, setMem_sUnionSet_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨y, hyx, hzy⟩
    exact ⟨trcl hV y, (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨y, hyx, rfl⟩, hzy⟩
  · rintro ⟨T, hT, hzT⟩
    obtain ⟨y, hyx, hyT⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hT
    change T = trcl hV y at hyT
    exact ⟨y, hyx, hyT.symm ▸ hzT⟩

/-- Transitive closure of a singleton `{x}`:
$\mathrm{trcl}(\{x\}^V) = \{x\}^V \cup^V \mathrm{trcl}(x)$. -/
theorem trcl_singletonSet (x : V) :
    trcl hV (singletonSet hV x) = unionSet hV (singletonSet hV x) (trcl hV x) := by
  refine ext_of_model hV fun z ↦ (mem_trcl_iff_mem_or hV).trans ?_
  rw [setMem_unionSet_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨y, hy, hzy⟩
    rwa [(setMem_singletonSet_iff hV).mp hy] at hzy
  · intro hzx
    exact ⟨x, (setMem_singletonSet_iff hV).mpr rfl, hzx⟩

end TransitiveClosureProps

end FirstOrder.Language
