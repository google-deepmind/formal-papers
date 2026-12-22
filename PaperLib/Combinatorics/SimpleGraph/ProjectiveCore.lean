/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DirectProductFactorization

/-!
# Factors of Core Graphs and Projectivity of Complete Graphs

This module establishes the structural properties of non-unit direct-product factors of connected
non-trivial core graphs (Okrasa–Rzążewski) and develops Larose–Tardif / Greenwell–Lovász
projectivity for simple graphs, proving that the triangle $K_3$ is projective.

## Main definitions

* `PaperLib.SimpleGraph.simpleTensorPow`: $\ell$-th direct (tensor) power $H^\ell$ of a loopless
  simple graph `H`.
* `PaperLib.SimpleGraph.IsIdempotentHom`, `PaperLib.SimpleGraph.IsProjectiveGraph`: idempotent
  homomorphisms $f \colon H^\ell \to H$ ($f(x, \dots, x) = x$) and projective simple graphs (every
  idempotent homomorphism for $\ell \ge 2$ is a coordinate projection).

## Main results

* `PaperLib.SimpleGraph.IsSymmCore.factor_properties`: if $H \simeq \prod_{i=1}^m H_i$ is a finite
  connected non-trivial core and no factor is isomorphic to $K_1^*$, then every factor $H_i$ is
  loopless, connected, non-trivial, a core, and homomorphically incomparable with $H_j$ for all
  $j \neq i$.
* `PaperLib.SimpleGraph.isProjectiveGraph_completeGraph_fin_three`: Greenwell–Lovász theorem that
  $K_3 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 3))$ is projective.

## References

* D. Greenwell, L. Lovász, *Applications of product colouring*, Acta Mathematica Academiae
  Scientiarum Hungaricae 25 (1974), 335–340, doi:10.1007/BF01886093.
* B. Larose, C. Tardif, *Hedetniemi's conjecture and largely reflexive trees / Projectivity and
  independent sets in powers of graphs*, Journal of Combinatorial Theory, Series B 80 (2000),
  doi:10.1006/jctb.2000.1985.
* K. Okrasa, P. Rzążewski, *Fine-grained complexity of the graph homomorphism problem for
  bounded-treewidth graphs*, SIAM Journal on Discrete Mathematics 35(2) (2021), 1215–1242,
  doi:10.1137/20M1353708.
* Robert Ganian, Thekla Hamm, Viktoriia Korchemna, Karolina Okrasa, Kirill Simonov, *The
  Fine-Grained Complexity of Graph Homomorphism Parameterized by Clique-Width*, arXiv:2210.06845
  (2022) (source licensed under CC BY 4.0).

## Tags

core graph, direct product, projective graph, idempotent polymorphism, Greenwell-Lovasz
-/

public section

open Function

namespace PaperLib.SimpleGraph

universe u

/-! ### 1. Necessary Conditions on Direct-Product Factors of a Core -/

section CoreFactors

/-- **Factors of a connected non-trivial core**: if a finite connected non-trivial core `H` has a
factorization `F : SymmFactorization H` in which no factor is isomorphic to `unitLoop` ($K_1^*$),
then every factor `F.factor i` is loopless, connected, non-trivial, a core, and homomorphically
incomparable with `F.factor j` for all `j ≠ i`. -/
theorem IsSymmCore.factor_properties {V : Type u} [Finite V] {H : SymmGraph V}
    (hconn : IsSymmConnected H) (hntriv : ¬ IsTrivialSymmGraph H) (hcore : IsSymmCore H)
    (F : SymmFactorization H)
    (hnoUnit : ∀ i : Fin F.m, ¬ Nonempty (SymmGraph.Iso (F.factor i) SymmGraph.unitLoop)) :
    ∀ i : Fin F.m,
      IsSymmLoopless (F.factor i) ∧
      IsSymmConnected (F.factor i) ∧
      ¬ IsTrivialSymmGraph (F.factor i) ∧
      IsSymmCore (F.factor i) ∧
      ∀ j : Fin F.m, j ≠ i →
        IsEmpty (SymmHom (F.factor i) (F.factor j)) ∧
        IsEmpty (SymmHom (F.factor j) (F.factor i)) := by
  classical
  have : Nonempty V := hconn.nonempty
  have hnbH : ¬ IsSymmBipartite H := fun hb ↦
    hntriv (isTrivialSymmGraph_iff.mpr (Or.inl hb))
  have hall_ne : ∀ j : Fin F.m, Nonempty (F.Carrier j) :=
    fun j ↦ ⟨F.iso (Classical.arbitrary V) j⟩
  have : Finite (∀ j, F.Carrier j) := Finite.of_equiv V F.iso.toEquiv
  have hfin : ∀ j : Fin F.m, Finite (F.Carrier j) := fun j ↦
    Finite.of_surjective (fun f : (∀ k, F.Carrier k) ↦ f j) fun x ↦
      ⟨fun k ↦ if h : k = j then h ▸ x else Classical.choice (hall_ne k), by simp⟩
  have hPcore : IsSymmCore (symmPiTensorProd F.factor) := hcore.of_iso F.iso
  have hPconn : IsSymmConnected (symmPiTensorProd F.factor) := hconn.of_iso F.iso
  intro i
  have := hall_ne i
  have := hfin i
  have hpi_surj : Surjective (symmPiProj F.factor i) := fun x ↦
    ⟨fun k ↦ if h : k = i then h ▸ x else Classical.choice (hall_ne k), by simp⟩
  have hi_conn : IsSymmConnected (F.factor i) := hPconn.of_surjective _ hpi_surj
  -- 1. Looplessness: any loop `v₀ ~ v₀` in `F.factor i` gives a constant-on-`i` endomorphism!
  have hi_loopless : IsSymmLoopless (F.factor i) := by
    intro v₀ hv₀
    let endo : SymmHom (symmPiTensorProd F.factor) (symmPiTensorProd F.factor) :=
      { toFun := fun x k ↦ if h : k = i then h ▸ v₀ else x k
        map_adj' := fun ⦃x y⦄ hxy ↦ (symmPiTensorProd_adj _ _ _).mpr fun k ↦ by
          by_cases hk : k = i
          · subst hk; simpa using hv₀
          · simpa [hk] using (symmPiTensorProd_adj _ _ _).mp hxy k }
    have hinj : Injective endo := (isSymmCore_iff_forall_injective.mp hPcore) endo
    have : Subsingleton (F.Carrier i) := ⟨fun a b ↦ by
      let xa : ∀ k, F.Carrier k := fun k ↦ if h : k = i then h ▸ a else Classical.choice (hall_ne k)
      let xb : ∀ k, F.Carrier k := fun k ↦ if h : k = i then h ▸ b else Classical.choice (hall_ne k)
      have heq : endo xa = endo xb := by
        funext k; by_cases hk : k = i <;> simp [endo, xa, xb, hk]
      simpa [xa, xb] using congrFun (hinj heq) i⟩
    exact hnoUnit i ⟨RelIso.mk
      { toFun := fun _ ↦ (), invFun := fun _ ↦ v₀
        left_inv := fun x ↦ Subsingleton.elim v₀ x, right_inv := fun _ ↦ rfl }
      (fun {a b} ↦ by
        simp only [SymmGraph.unitLoop_adj]
        exact ⟨fun _ ↦ by rw [Subsingleton.elim a v₀, Subsingleton.elim b v₀]; exact hv₀,
          fun _ ↦ trivial⟩)⟩
  -- 2. Non-triviality: a 2-coloring of `F.factor i` pulls back along `π_i` to `H`!
  have hi_ntriv : ¬ IsTrivialSymmGraph (F.factor i) := by
    rw [isTrivialSymmGraph_iff]
    rintro (hbip | ⟨v₀, hv₀⟩)
    · exact hnbH (hbip.pullback ((symmPiProj F.factor i).comp (SymmHom.ofIso F.iso)))
    · exact hi_loopless v₀ hv₀
  -- 3. Core: any endomorphism `g` of `F.factor i` lifts to an endomorphism of the product!
  have hi_core : IsSymmCore (F.factor i) := by
    rw [isSymmCore_iff_forall_injective]
    intro g a b hab
    let endo : SymmHom (symmPiTensorProd F.factor) (symmPiTensorProd F.factor) :=
      { toFun := fun x k ↦ if h : k = i then h ▸ g (h ▸ x k) else x k
        map_adj' := fun ⦃x y⦄ hxy ↦ (symmPiTensorProd_adj _ _ _).mpr fun k ↦ by
          by_cases hk : k = i
          · subst hk; simpa using g.map_adj ((symmPiTensorProd_adj _ _ _).mp hxy k)
          · simpa [hk] using (symmPiTensorProd_adj _ _ _).mp hxy k }
    have hinj : Injective endo := (isSymmCore_iff_forall_injective.mp hPcore) endo
    let xa : ∀ k, F.Carrier k := fun k ↦ if h : k = i then h ▸ a else Classical.choice (hall_ne k)
    let xb : ∀ k, F.Carrier k := fun k ↦ if h : k = i then h ▸ b else Classical.choice (hall_ne k)
    have heq : endo xa = endo xb := by
      funext k
      by_cases hk : k = i
      · subst hk; simpa [endo, xa, xb] using hab
      · simp [endo, xa, xb, hk]
    simpa [xa, xb] using congrFun (hinj heq) i
  -- 4. Pairwise homomorphic incomparability: since `F.factor i` and `F.factor j` are non-trivial,
  --    each has `≥ 2` vertices; a hom `f : F.factor j → F.factor i` for `j ≠ i` induces an
  --    endomorphism ignoring coordinate `i`!
  have hincomp : ∀ (r s : Fin F.m), r ≠ s → IsEmpty (SymmHom (F.factor r) (F.factor s)) := by
    intro r s hrs
    refine ⟨fun f ↦ ?_⟩
    have := hall_ne s
    have := hfin s
    have hs_nb : ¬ IsSymmBipartite (F.factor s) := fun hb ↦
      hnbH (hb.pullback ((symmPiProj F.factor s).comp (SymmHom.ofIso F.iso)))
    have hs_nt : Nontrivial (F.Carrier s) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      have hs_conn : IsSymmConnected (F.factor s) := hPconn.of_surjective (symmPiProj F.factor s)
        fun x ↦ ⟨fun k ↦ if h : k = s then h ▸ x else Classical.choice (hall_ne k), by simp⟩
      exact hnoUnit s (subsingleton_connected_not_bipartite_iso_unitLoop hs_conn hs_nb)
    obtain ⟨a, b, hab⟩ := hs_nt
    let endo : SymmHom (symmPiTensorProd F.factor) (symmPiTensorProd F.factor) :=
      { toFun := fun x k ↦ if h : k = s then h ▸ f (x r) else x k
        map_adj' := fun ⦃x y⦄ hxy ↦ (symmPiTensorProd_adj _ _ _).mpr fun k ↦ by
          by_cases hk : k = s
          · subst hk; simpa using f.map_adj ((symmPiTensorProd_adj _ _ _).mp hxy r)
          · simpa [hk] using (symmPiTensorProd_adj _ _ _).mp hxy k }
    have hinj : Injective endo := (isSymmCore_iff_forall_injective.mp hPcore) endo
    let xa : ∀ k, F.Carrier k := fun k ↦ if h : k = s then h ▸ a else Classical.choice (hall_ne k)
    let xb : ∀ k, F.Carrier k := fun k ↦ if h : k = s then h ▸ b else Classical.choice (hall_ne k)
    have heq : endo xa = endo xb := by
      funext k
      by_cases hk : k = s
      · subst hk; simp [endo, xa, xb, hrs]
      · simp [endo, xa, xb, hk]
    exact hab (by simpa [xa, xb] using congrFun (hinj heq) s)
  exact ⟨hi_loopless, hi_conn, hi_ntriv, hi_core,
    fun j hji ↦ ⟨hincomp i j hji.symm, hincomp j i hji⟩⟩

end CoreFactors

/-! ### 2. Idempotent Polymorphisms and Projectivity of $K_3$ -/

section Projectivity

/-- $\ell$-th direct (tensor) power $H^\ell$ of a loopless simple graph `H`. -/
def simpleTensorPow {V : Type*} (H : _root_.SimpleGraph V) (ℓ : ℕ) :
    _root_.SimpleGraph (Fin ℓ → V) where
  Adj u v := u ≠ v ∧ ∀ q : Fin ℓ, H.Adj (u q) (v q)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, fun q ↦ (h q).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem simpleTensorPow_adj {V : Type*} {H : _root_.SimpleGraph V} {ℓ : ℕ} (u v : Fin ℓ → V) :
    (simpleTensorPow H ℓ).Adj u v ↔ u ≠ v ∧ ∀ q : Fin ℓ, H.Adj (u q) (v q) :=
  Iff.rfl

@[simp]
theorem simpleTensorPow_zero_adj {V : Type*} (H : _root_.SimpleGraph V) (u v : Fin 0 → V) :
    ¬ (simpleTensorPow H 0).Adj u v :=
  fun h ↦ h.1 (Subsingleton.elim u v)

theorem simpleTensorPow_adj_of_pos {V : Type*} {H : _root_.SimpleGraph V} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (u v : Fin ℓ → V) :
    (simpleTensorPow H ℓ).Adj u v ↔ ∀ q : Fin ℓ, H.Adj (u q) (v q) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ H.loopless.irrefl (u ⟨0, hℓ⟩) (heq ▸ h ⟨0, hℓ⟩), h⟩⟩

/-- For $\ell \ge 1$, `ofSimpleGraph (simpleTensorPow H ℓ)` coincides with
`symmTensorPow (ofSimpleGraph H) ℓ`. -/
theorem ofSimpleGraph_simpleTensorPow {V : Type*} (H : _root_.SimpleGraph V) {ℓ : ℕ}
    (hℓ : 0 < ℓ) :
    ofSimpleGraph (simpleTensorPow H ℓ) = symmTensorPow (ofSimpleGraph H) ℓ := by
  ext u v
  simp [simpleTensorPow_adj_of_pos hℓ]

/-- A homomorphism $f \colon H^\ell \to_g H$ is **idempotent** if $f(x, \dots, x) = x$ for all
$x \in V$. -/
@[expose]
def IsIdempotentHom {V : Type*} {H : _root_.SimpleGraph V} {ℓ : ℕ}
    (f : simpleTensorPow H ℓ →g H) : Prop :=
  ∀ x : V, f (fun _ ↦ x) = x

/-- A loopless simple graph `H` is **projective** if for every $\ell \ge 2$, every idempotent
homomorphism $f \colon H^\ell \to_g H$ is a coordinate projection $\pi_q$. -/
@[expose]
def IsProjectiveGraph {V : Type*} (H : _root_.SimpleGraph V) : Prop :=
  ∀ ⦃ℓ : ℕ⦄, 2 ≤ ℓ → ∀ f : simpleTensorPow H ℓ →g H, IsIdempotentHom f →
    ∃ q : Fin ℓ, ∀ v : Fin ℓ → V, f v = v q

private theorem exists_other_fin3 (x : Fin 3) :
    ∃ y z : Fin 3, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  fin_cases x
  · exact ⟨1, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 2, by decide, by decide, by decide⟩
  · exact ⟨0, 1, by decide, by decide, by decide⟩

private theorem eq_of_ne_ne_fin3 {fv x y z : Fin 3} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hfz : fv ≠ z) (hfy : fv ≠ y) : fv = x := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases fv <;> simp_all

/-- **Greenwell–Lovász theorem**: the complete graph
$K_3 = (\top : \mathrm{SimpleGraph}\ (\mathrm{Fin}\ 3))$ is projective. -/
theorem isProjectiveGraph_completeGraph_fin_three :
    IsProjectiveGraph (⊤ : _root_.SimpleGraph (Fin 3)) := by
  classical
  intro ℓ hℓ f hf
  have hℓ_pos : 0 < ℓ := by omega
  let tup : Finset (Fin ℓ) → Fin 3 → Fin 3 → (Fin ℓ → Fin 3) :=
    fun A x y i ↦ if i ∈ A then x else y
  have hadj : ∀ u v : Fin ℓ → Fin 3,
      (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj u v ↔ ∀ i, u i ≠ v i := by
    intro u v; simp [simpleTensorPow_adj_of_pos hℓ_pos]
  -- Step 1: On two-valued tuples `tup A x y` (`x ≠ y`), `f (tup A x y) ∈ {x, y}`
  have htup_mem : ∀ (A : Finset (Fin ℓ)) {x y : Fin 3}, x ≠ y →
      f (tup A x y) = x ∨ f (tup A x y) = y := by
    intro A x y hxy
    have hthird : ∃ z : Fin 3, z ≠ x ∧ z ≠ y :=
      ⟨⟨(6 - x.val - y.val) % 3, by omega⟩,
        by fin_cases x <;> fin_cases y <;> simp_all,
        by fin_cases x <;> fin_cases y <;> simp_all⟩
    obtain ⟨z, hzx, hzy⟩ := hthird
    have hadj_z : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj
        (tup A x y) (fun _ ↦ z) := by
      rw [hadj]; intro i; dsimp [tup]; split_ifs <;> [exact hzx.symm; exact hzy.symm]
    have hnez : f (tup A x y) ≠ z := by
      have := f.map_adj hadj_z
      rwa [hf z] at this
    generalize f (tup A x y) = v₀ at hnez ⊢
    fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases v₀ <;> simp_all
  -- Step 2: Uniformity on `A`: `f (tup A 0 1) = 0 ↔ ∀ x ≠ y, f (tup A x y) = x`
  let U : Finset (Fin ℓ) → Prop := fun A ↦ f (tup A 0 1) = 0
  have hU_iff : ∀ A : Finset (Fin ℓ),
      (U A → ∀ ⦃x y : Fin 3⦄, x ≠ y → f (tup A x y) = x) ∧
      (¬ U A → ∀ ⦃x y : Fin 3⦄, x ≠ y → f (tup A x y) = y) := by
    have hstep : ∀ (B : Finset (Fin ℓ)) {a b c : Fin 3}, a ≠ b → b ≠ c → c ≠ a →
        f (tup B a b) = a → f (tup B b a) = b ∧ f (tup B c a) = c ∧ f (tup B b c) = b ∧
          f (tup B a c) = a ∧ f (tup B c b) = c := by
      intro B a b c hab hbc hca hfa
      have hba : f (tup B b a) = b := by
        have hadj1 : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj
            (tup B a b) (tup B b a) := by
          rw [hadj]; intro i; dsimp [tup]; split_ifs <;> [exact hab; exact hab.symm]
        have hne1 : f (tup B b a) ≠ a := by
          have h := (f.map_adj hadj1).symm
          rwa [hfa] at h
        exact (htup_mem B hab.symm).resolve_right hne1
      have hca_eq : f (tup B c a) = c := by
        have hadj2 : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj
            (tup B a b) (tup B c a) := by
          rw [hadj]; intro i; dsimp [tup]; split_ifs <;> [exact hca.symm; exact hab.symm]
        have hne2 : f (tup B c a) ≠ a := by
          have h := (f.map_adj hadj2).symm
          rwa [hfa] at h
        exact (htup_mem B hca).resolve_right hne2
      have hbc_eq : f (tup B b c) = b := by
        have hadj3 : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj
            (tup B c a) (tup B b c) := by
          rw [hadj]; intro i; dsimp [tup]; split_ifs <;> [exact hbc.symm; exact hca.symm]
        have hne3 : f (tup B b c) ≠ c := by
          have h := (f.map_adj hadj3).symm
          rwa [hca_eq] at h
        exact (htup_mem B hbc).resolve_right hne3
      have hcb_eq : f (tup B c b) = c := by
        have hadj5 : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj
            (tup B b c) (tup B c b) := by
          rw [hadj]; intro i; dsimp [tup]; split_ifs <;> [exact hbc; exact hbc.symm]
        have hne5 : f (tup B c b) ≠ b := by
          have h := (f.map_adj hadj5).symm
          rwa [hbc_eq] at h
        exact (htup_mem B hbc.symm).resolve_right hne5
      have hac_eq : f (tup B a c) = a := by
        have hadj6 : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj
            (tup B c b) (tup B a c) := by
          rw [hadj]; intro i; dsimp [tup]; split_ifs <;> [exact hca; exact hbc]
        have hne6 : f (tup B a c) ≠ c := by
          have h := (f.map_adj hadj6).symm
          rwa [hcb_eq] at h
        exact (htup_mem B hca.symm).resolve_right hne6
      exact ⟨hba, hca_eq, hbc_eq, hac_eq, hcb_eq⟩
    intro A
    refine ⟨fun hUA x y hxy ↦ ?_, fun hnUA x y hxy ↦ ?_⟩
    · obtain ⟨h10, h20, h12, h02, h21⟩ :=
        hstep A (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide) hUA
      fin_cases x <;> fin_cases y <;> simp_all [U]
    · have hf01 : f (tup A 0 1) = 1 := (htup_mem A (by decide)).resolve_left hnUA
      have heq_c : ∀ u v, tup Aᶜ v u = tup A u v := fun u v ↦ by
        funext i; dsimp [tup]; by_cases hi : i ∈ A <;> simp [hi]
      have hf10c : f (tup Aᶜ 1 0) = 1 := by rwa [heq_c]
      obtain ⟨h01c, h21c, h02c, h12c, h20c⟩ :=
        hstep Aᶜ (a := 1) (b := 0) (c := 2) (by decide) (by decide) (by decide) hf10c
      rw [← heq_c]
      fin_cases x <;> fin_cases y <;> simp_all
  -- Step 3: Ultrafilter properties of `U`
  have hU_compl : ∀ A : Finset (Fin ℓ), U Aᶜ ↔ ¬ U A := by
    intro A
    have heq : tup Aᶜ 0 1 = tup A 1 0 := by
      funext i; dsimp [tup]; by_cases hi : i ∈ A <;> simp [hi]
    constructor
    · intro hAc hA
      have : f (tup A 1 0) = 1 := (hU_iff A).1 hA (by decide)
      rw [← heq] at this
      exact absurd (hAc.symm.trans this) (by decide)
    · intro hnA
      have : f (tup A 1 0) = 0 := (hU_iff A).2 hnA (by decide)
      rwa [← heq] at this
  have hU_disj : ∀ {A B : Finset (Fin ℓ)}, Disjoint A B → ¬ (U A ∧ U B) := by
    intro A B hdisj ⟨hA, hB⟩
    have hadj_AB : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj
        (tup A 0 1) (tup B 0 2) := by
      rw [hadj]; intro i; dsimp [tup]
      by_cases hiA : i ∈ A
      · have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
        simp [hiA, hiB]
      · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    have h0 : f (tup A 0 1) = 0 := hA
    have h0' : f (tup B 0 2) = 0 := (hU_iff B).1 hB (by decide)
    exact (f.map_adj hadj_AB) (h0.trans h0'.symm)
  have hU_union : ∀ {A B : Finset (Fin ℓ)}, Disjoint A B → U (A ∪ B) → U A ∨ U B := by
    intro A B hdisj hAB
    by_contra hnor
    push Not at hnor
    let C := (A ∪ B)ᶜ
    have hC : ¬ U C := fun hUC ↦ (hU_compl (A ∪ B)).mp hUC hAB
    let w : Fin ℓ → Fin 3 := fun i ↦ if i ∈ A then 0 else if i ∈ B then 1 else 2
    have hwA : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj w (tup A 1 0) := by
      rw [hadj]; intro i; dsimp [w, tup]
      by_cases hiA : i ∈ A
      · simp [hiA]
      · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    have hwB : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj w (tup B 2 1) := by
      rw [hadj]; intro i; dsimp [w, tup]
      by_cases hiA : i ∈ A
      · have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
        simp [hiA, hiB]
      · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    have hwC : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj w (tup C 0 2) := by
      rw [hadj]; intro i; dsimp [w, tup, C]
      by_cases hiA : i ∈ A
      · simp [hiA]
      · by_cases hiB : i ∈ B <;> simp [hiA, hiB]
    have hne0 : f w ≠ 0 := by
      have hfA : f (tup A 1 0) = 0 := (hU_iff A).2 hnor.1 (by decide)
      have h := f.map_adj hwA
      rwa [hfA] at h
    have hne1 : f w ≠ 1 := by
      have hfB : f (tup B 2 1) = 1 := (hU_iff B).2 hnor.2 (by decide)
      have h := f.map_adj hwB
      rwa [hfB] at h
    have hne2 : f w ≠ 2 := by
      have hfC : f (tup C 0 2) = 2 := (hU_iff C).2 hC (by decide)
      have h := f.map_adj hwC
      rwa [hfC] at h
    generalize f w = fw at hne0 hne1 hne2
    fin_cases fw <;> simp_all
  have hU_univ : U Finset.univ := by
    have : tup Finset.univ 0 1 = fun _ ↦ 0 := by funext i; simp [tup]
    dsimp [U]; rw [this, hf 0]
  have hU_not_empty : ¬ U ∅ := by
    have : tup ∅ 0 1 = fun _ ↦ 1 := by funext i; simp [tup]
    dsimp [U]; rw [this, hf 1]; decide
  -- Find a singleton `{q}` in `U` by induction on `Finset.card`
  have hex_sing : ∃ q : Fin ℓ, U {q} := by
    suffices h : ∀ (S : Finset (Fin ℓ)), U S → ∃ q ∈ S, U {q} by
      obtain ⟨q, _, hq⟩ := h Finset.univ hU_univ
      exact ⟨q, hq⟩
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; exact (hU_not_empty h).elim
    | @insert a s ha ih =>
        intro hins
        have hdisj : Disjoint ({a} : Finset (Fin ℓ)) s := Finset.disjoint_singleton_left.mpr ha
        have heq : insert a s = ({a} : Finset (Fin ℓ)) ∪ s := (Finset.singleton_union a s).symm
        rw [heq] at hins
        rcases hU_union hdisj hins with haU | hsU
        · exact ⟨a, Finset.mem_insert_self a s, haU⟩
        · obtain ⟨q, hqs, hqU⟩ := ih hsU
          exact ⟨q, Finset.mem_insert_of_mem hqs, hqU⟩
  obtain ⟨q, hqU⟩ := hex_sing
  have hU_superset : ∀ {S : Finset (Fin ℓ)}, q ∈ S → U S := by
    intro S hqS
    by_contra hnS
    have hSc : U Sᶜ := (hU_compl S).mpr hnS
    exact hU_disj (Finset.disjoint_singleton_left.mpr (Finset.mem_compl.not.mpr (not_not.mpr hqS)))
      ⟨hqU, hSc⟩
  -- Step 4: Evaluate `f v` on any `v : Fin ℓ → Fin 3`
  refine ⟨q, fun v ↦ ?_⟩
  obtain ⟨y, z, hxy, hxz, hyz⟩ := exists_other_fin3 (v q)
  let S₁ : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ v i ≠ z
  let S₂ : Finset (Fin ℓ) := Finset.univ.filter fun i ↦ v i ≠ y
  have hqS₁ : q ∈ S₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hxz⟩
  have hqS₂ : q ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hxy⟩
  have hadj₁ : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj v (tup S₁ z (v q)) := by
    rw [hadj]; intro i; dsimp [tup, S₁]
    by_cases hi : v i ≠ z
    · simp [hi]
    · push Not at hi; simp [hi, hxz.symm]
  have hadj₂ : (simpleTensorPow (⊤ : _root_.SimpleGraph (Fin 3)) ℓ).Adj v (tup S₂ y (v q)) := by
    rw [hadj]; intro i; dsimp [tup, S₂]
    by_cases hi : v i ≠ y
    · simp [hi]
    · push Not at hi; simp [hi, hxy.symm]
  have hfz : f (tup S₁ z (v q)) = z := (hU_iff S₁).1 (hU_superset hqS₁) hxz.symm
  have hfy : f (tup S₂ y (v q)) = y := (hU_iff S₂).1 (hU_superset hqS₂) hxy.symm
  have hnez : f v ≠ z := by
    have h := f.map_adj hadj₁
    rwa [hfz] at h
  have hney : f v ≠ y := by
    have h := f.map_adj hadj₂
    rwa [hfy] at h
  exact eq_of_ne_ne_fin3 hxy hxz hyz hnez hney

end Projectivity

end PaperLib.SimpleGraph
