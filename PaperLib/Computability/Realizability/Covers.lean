module

public import PaperLib.Computability.Realizability.Assembly
public import PaperLib.Computability.Realizability.Topos

/-!
# Assembly Embedding, Epimorphic Covers, and Canonical Partitioned Covers

This module constructs the full and faithful product-preserving embedding
$\iota : \mathsf{Asm}(A, A') \hookrightarrow \mathsf{RT}(A, A')$ (`Assembly.toRTObj`,
`Assembly.toRTObj_prodAsm`, `AssemblyHom.toRTHom`, `Assembly.toRTHomEquiv`, `AsmCat.toRTFunctor`,
`AsmCat.toRTFunctorFullyFaithful`), defines covers (`RTFuncRel.IsCover`, `RTHom.IsCover`) and the
subobject-classifier object $\Omega$ (`omegaRTObj`), characterizes covers as categorical
epimorphisms (`RTHom.IsCover.epi`, `RTHom.isCover_of_epi`, `RTHom.isCover_iff_epi`), and builds the
canonical partitioned assembly cover $\varepsilon_X : \iota(\widehat{X}) \to X$
(`RTObj.partCoverAsm`, `RTObj.isPartitioned_partCoverAsm`, `RTObj.partCoverHom`,
`RTObj.isCover_partCoverHom`) under standard Lean axioms.

## Main declarations

- `Realizability.Assembly.toRTObj`, `Realizability.Assembly.toRTObj_prodAsm`,
  `Realizability.AssemblyHom.toRTFuncRel`, `Realizability.AssemblyHom.toRTHom`,
  `Realizability.Assembly.ofRTHom`, `Realizability.Assembly.toRTHomEquiv`,
  `Realizability.AsmCat.toRTFunctor`, `Realizability.AsmCat.toRTFunctorFullyFaithful`,
  `Realizability.AsmCat.instFullToRTFunctor`, `Realizability.AsmCat.instFaithfulToRTFunctor`:
  full and faithful embedding of assemblies into $\mathsf{RT}(A, A')$.
- `Realizability.RTFuncRel.IsCover`, `Realizability.RTHom.IsCover`,
  `Realizability.RTHom.IsCover.id`, `Realizability.RTHom.IsCover.comp`,
  `Realizability.RTHom.IsCover.of_comp`, `Realizability.RTHom.IsCover.cancel_right`,
  `Realizability.RTHom.IsCover.epi`: covers and their closure and cancellation properties.
- `Realizability.omegaRTObj`, `Realizability.RTHom.isCover_of_epi`,
  `Realizability.RTHom.isCover_iff_epi`: subobject-classifier object $\Omega$ and equivalence
  between covers and epimorphisms.
- `Realizability.RTObj.partCoverAsm`, `Realizability.RTObj.isPartitioned_partCoverAsm`,
  `Realizability.RTObj.partCoverHom`, `Realizability.RTObj.isCover_partCoverHom`: canonical
  partitioned assembly cover of any object of $\mathsf{RT}(A, A')$.

## References

* Andrej Bauer, *Instance reducibility and Weihrauch degrees*, arXiv:2106.01734 (2021) (source
  licensed under CC BY 4.0).
-/

public section

namespace Realizability

open PartialCombinatoryAlgebra CategoryTheory

universe u v w z

section TermHelpers

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

private lemma mem_eval_app {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b c : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp a b) :
    c ∈ (t₁.app t₂).eval env := mem_pappPart_iff.mpr ⟨a, ha, b, hb, hc⟩

private lemma mem_eval_app₂ {n : ℕ} {t₀ t₁ t₂ : PCATerm A n} {env : Fin n → A} {f a b c : A}
    (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hc : c ∈ papp₂ f a b) :
    c ∈ ((t₀.app t₁).app t₂).eval env :=
  let ⟨_, hu, huc⟩ := mem_papp₂_iff.mp hc; mem_eval_app (mem_eval_app hf ha hu) hb huc

private lemma mem_eval_app₃ {n : ℕ} {t₀ t₁ t₂ t₃ : PCATerm A n} {env : Fin n → A}
    {f a b c d : A} (hf : f ∈ t₀.eval env) (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env)
    (hc : c ∈ t₃.eval env) (hd : d ∈ papp₃ f a b c) :
    d ∈ (((t₀.app t₁).app t₂).app t₃).eval env :=
  let ⟨_, hu, hud⟩ := mem_papp₃_iff.mp hd; mem_eval_app (mem_eval_app₂ hf ha hb hu) hc hud

private lemma mem_eval_pair_term {n : ℕ} {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) :
    pair a b ∈ ((PCATerm.const pairComb).app t₁ |>.app t₂).eval env :=
  mem_eval_app₂ (Part.mem_some pairComb) ha hb (by simp only [papp₂_pairComb, Part.mem_some_iff])

private lemma mem_eval_capp {n : ℕ} (c : A) {t : PCATerm A n} {env : Fin n → A} {a b : A}
    (ha : a ∈ t.eval env) (hb : b ∈ papp c a) : b ∈ ((PCATerm.const c).app t).eval env :=
  mem_eval_app (Part.mem_some c) ha hb

private lemma mem_eval_capp₂ {n : ℕ} (c : A) {t₁ t₂ : PCATerm A n} {env : Fin n → A} {a b d : A}
    (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (hd : d ∈ papp₂ c a b) :
    d ∈ (((PCATerm.const c).app t₁).app t₂).eval env :=
  mem_eval_app₂ (Part.mem_some c) ha hb hd

private lemma mem_eval_capp₃ {n : ℕ} (c : A) {t₁ t₂ t₃ : PCATerm A n} {env : Fin n → A}
    {a b e d : A} (ha : a ∈ t₁.eval env) (hb : b ∈ t₂.eval env) (he : e ∈ t₃.eval env)
    (hd : d ∈ papp₃ c a b e) :
    d ∈ ((((PCATerm.const c).app t₁).app t₂).app t₃).eval env :=
  mem_eval_app₃ (Part.mem_some c) ha hb he hd

private lemma mem_ev₁_0 (x : A) : x ∈ (PCATerm.var (0 : Fin 1)).eval ![x] := Part.mem_some x

private lemma mem_ev₂_0 (x y : A) : x ∈ (PCATerm.var (0 : Fin 2)).eval ![x, y] := Part.mem_some x

private lemma mem_ev₂_1 (x y : A) : y ∈ (PCATerm.var (1 : Fin 2)).eval ![x, y] := Part.mem_some y

private lemma mem_ev₃_0 (x y z : A) : x ∈ (PCATerm.var (0 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some x

private lemma mem_ev₃_1 (x y z : A) : y ∈ (PCATerm.var (1 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some y

private lemma mem_ev₃_2 (x y z : A) : z ∈ (PCATerm.var (2 : Fin 3)).eval ![x, y, z] :=
  Part.mem_some z

private def pairSplitComb (f g : A) : A :=
  abst₁ (.app (.app (.const pairComb) (.app (.const f) (.var 0))) (.app (.const g) (.var 0)))

private lemma pairSplitComb_mem {f g : A} (hf : f ∈ A') (hg : g ∈ A') : pairSplitComb f g ∈ A' :=
  abst₁_mem ⟨⟨pairComb_mem A', hf, trivial⟩, hg, trivial⟩

private lemma mem_papp_pairSplitComb {f g x a b : A} (ha : a ∈ papp f x) (hb : b ∈ papp g x) :
    pair a b ∈ papp (pairSplitComb f g) x :=
  mem_papp_abst₁ (mem_eval_pair_term (mem_eval_capp _ (mem_ev₁_0 x) ha)
    (mem_eval_capp _ (mem_ev₁_0 x) hb))

private def sndTransSymmComb (symm tr : A) : A :=
  abst₂ (.app (.app (.const tr) (.app (.const symm) (.app (.const sndComb) (.var 0))))
    (.app (.const sndComb) (.var 1)))

private lemma sndTransSymmComb_mem {symm tr : A} (hs : symm ∈ A') (ht : tr ∈ A') :
    sndTransSymmComb symm tr ∈ A' :=
  abst₂_mem ⟨⟨ht, hs, sndComb_mem A', trivial⟩, sndComb_mem A', trivial⟩

private lemma mem_papp₂_sndTransSymmComb {symm tr u₁ u₂ q₁ q₁' q₂ d : A}
    (hq₁ : q₁ ∈ papp sndComb u₁) (hq₂ : q₂ ∈ papp sndComb u₂)
    (hq₁' : q₁' ∈ papp symm q₁) (hd : d ∈ papp₂ tr q₁' q₂) :
    d ∈ papp₂ (sndTransSymmComb symm tr) u₁ u₂ :=
  mem_papp₂_abst₂ (mem_eval_capp₂ _ (mem_eval_capp _ (mem_eval_capp _ (mem_ev₂_0 u₁ u₂) hq₁) hq₁')
    (mem_eval_capp _ (mem_ev₂_1 u₁ u₂) hq₂) hd)

end TermHelpers

/-! ### Full and faithful embedding $\mathsf{Asm}(A, A') \hookrightarrow \mathsf{RT}(A, A')$ -/

namespace Assembly

variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- Embeds an assembly `S` over `A` as an object $\iota(S)$ of $\mathsf{RT}(A, A')$ with
$(x =_{\iota(S)} y) := \{r \in A \mid x = y \land r \Vdash_S x\}$. -/
@[expose] def toRTObj (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) : RTObj.{u, v} A' where
  carrier := S.carrier
  eqRel x y := {r : A | x = y ∧ S.Realizes r x}
  exists_symm := by
    exact ⟨iComb, iComb_mem A', fun _ _ p ⟨hxy, hp⟩ ↦ ⟨p, by simp, hxy.symm, hxy ▸ hp⟩⟩
  exists_trans := by
    exact ⟨kComb, A'.kComb_mem, fun _ _ _ p _ ⟨hxy, hp⟩ ⟨hyz, _⟩ ↦ ⟨p, by simp, hxy.trans hyz, hp⟩⟩

@[simp, grind =] lemma mem_eqRel_toRTObj_iff {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    {x y : S.carrier} {r : A} :
    r ∈ (S.toRTObj A').eqRel x y ↔ x = y ∧ S.Realizes r x := Iff.rfl

lemma mem_extent_toRTObj_iff {A' : ElementarySubPCA A} {S : Assembly.{u, v} A}
    {x : S.carrier} {r : A} :
    r ∈ (S.toRTObj A').extent x ↔ S.Realizes r x :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- The assembly embedding $\iota$ preserves binary products strictly:
`(S.prodAsm T).toRTObj A' = (S.toRTObj A').prodObj (T.toRTObj A')`. -/
theorem toRTObj_prodAsm (A' : ElementarySubPCA A) (S : Assembly.{u, v} A)
    (T : Assembly.{u, w} A) :
    (S.prodAsm T).toRTObj A' = (S.toRTObj A').prodObj (T.toRTObj A') := by
  apply RTObj.mk_eq_mk
  funext (p : S.carrier × T.carrier) (p' : S.carrier × T.carrier)
  ext r
  change (p = p' ∧ (S.prodAsm T).Realizes r p) ↔
    (∃ a ∈ papp fstComb r, a ∈ (S.toRTObj A').eqRel p.1 p'.1) ∧
      (∃ b ∈ papp sndComb r, b ∈ (T.toRTObj A').eqRel p.2 p'.2)
  rw [realizes_prodAsm_iff]
  refine ⟨fun ⟨hpp', ⟨a, ha, hsa⟩, ⟨b, hb, htb⟩⟩ ↦ ?_,
    fun ⟨⟨a, ha, hp₁, hsa⟩, ⟨b, hb, hp₂, htb⟩⟩ ↦ ⟨Prod.ext hp₁ hp₂, ⟨a, ha, hsa⟩, ⟨b, hb, htb⟩⟩⟩
  subst hpp'
  exact ⟨⟨a, ha, rfl, hsa⟩, ⟨b, hb, rfl, htb⟩⟩

end Assembly

namespace AssemblyHom

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {S : Assembly.{u, v} A} {T : Assembly.{u, w} A} {U : Assembly.{u, z} A}

/-- Functional relation $F_f : \iota(S) \looparrowright \iota(T)$ associated to `f : AssemblyHom`
with $F_f(x, y) := \{s \in A \mid f(x) = y \land s \Vdash_S x\}$. -/
def toRTFuncRel (f : AssemblyHom A' S T) : RTFuncRel (S.toRTObj A') (T.toRTObj A') where
  rel x y := {s : A | f x = y ∧ S.Realizes s x}
  exists_strict_left := ⟨iComb, iComb_mem A', fun _ _ s ⟨_, hs⟩ ↦ ⟨s, by simp, rfl, hs⟩⟩
  exists_strict_right := ⟨f.tracker, f.tracker_mem, fun _ _ _ ⟨hfy, hs⟩ ↦ by
    obtain ⟨t, ht, hft⟩ := f.tracker_realizes hs; exact ⟨t, ht, rfl, hfy ▸ hft⟩⟩
  exists_extensional := ⟨abst₃ (.var 0), abst₃_mem trivial,
    fun _ _ _ _ p _ _ ⟨hxx', hp⟩ ⟨hyy', _⟩ ⟨hfy, _⟩ ↦
      ⟨p, mem_papp₃_abst₃ (Part.mem_some p), hxx' ▸ hfy.trans hyy', hxx' ▸ hp⟩⟩
  exists_singleValued := ⟨abst₂ (.app (.const f.tracker) (.var 0)),
    abst₂_mem ⟨f.tracker_mem, trivial⟩,
    fun _ _ _ u v ⟨hfy, hu⟩ ⟨hfy', _⟩ ↦ by
      obtain ⟨t, ht, hft⟩ := f.tracker_realizes hu
      exact ⟨t, mem_papp₂_abst₂ (mem_eval_capp _ (mem_ev₂_0 u v) ht),
        hfy.symm.trans hfy', hfy ▸ hft⟩⟩
  exists_total := ⟨iComb, iComb_mem A', fun x p ⟨_, hp⟩ ↦ ⟨f x, p, by simp, rfl, hp⟩⟩

@[simp, grind =] lemma mem_rel_toRTFuncRel_iff {f : AssemblyHom A' S T}
    {x : S.carrier} {y : T.carrier} {s : A} :
    s ∈ f.toRTFuncRel.rel x y ↔ f x = y ∧ S.Realizes s x := by rfl

/-- Embeds an assembly morphism `f : AssemblyHom A' S T` as a morphism in $\mathsf{RT}(A, A')$. -/
def toRTHom (f : AssemblyHom A' S T) : RTHom A' (S.toRTObj A') (T.toRTObj A') :=
  RTHom.mk f.toRTFuncRel

lemma toRTHom_def (f : AssemblyHom A' S T) : f.toRTHom = RTHom.mk f.toRTFuncRel := by rfl

@[simp] theorem toRTHom_id (A' : ElementarySubPCA A) (S : Assembly.{u, v} A) :
    (AssemblyHom.id A' S).toRTHom = RTHom.id (S.toRTObj A') := by
  rw [toRTHom_def, RTHom.id_def, RTHom.mk_eq_mk_iff, RTFuncRel.entails_iff]
  refine ⟨iComb, iComb_mem A', fun (x y : S.carrier) s hs ↦ ⟨s, by simp, ?_⟩⟩
  rcases mem_rel_toRTFuncRel_iff.mp hs with ⟨hxy, hsS⟩
  exact RTFuncRel.mem_rel_id_iff.mpr ⟨by simpa using hxy, hsS⟩

@[simp] theorem toRTHom_comp (g : AssemblyHom A' T U) (f : AssemblyHom A' S T) :
    (g.comp f).toRTHom = g.toRTHom.comp f.toRTHom := by
  rw [toRTHom_def, toRTHom_def, toRTHom_def, RTHom.comp_mk, RTHom.mk_eq_mk_iff,
    RTFuncRel.entails_iff]
  refine ⟨pairSplitComb iComb f.tracker, pairSplitComb_mem (iComb_mem A') f.tracker_mem,
    fun x y s hs ↦ ?_⟩
  rcases mem_rel_toRTFuncRel_iff.mp hs with ⟨hgf, hsS⟩
  obtain ⟨t, ht, hft⟩ := f.tracker_realizes hsS
  refine ⟨pair s t, mem_papp_pairSplitComb (by simp) ht, ?_⟩
  rw [RTFuncRel.mem_rel_comp_iff]
  exact ⟨f x, ⟨s, by simp, mem_rel_toRTFuncRel_iff.mpr ⟨rfl, hsS⟩⟩,
    ⟨t, by simp, mem_rel_toRTFuncRel_iff.mpr ⟨hgf, hft⟩⟩⟩

/-- Faithfulness of the assembly embedding: `AssemblyHom.toRTHom` is injective. -/
theorem toRTHom_injective :
    Function.Injective (AssemblyHom.toRTHom : AssemblyHom A' S T → _) := by
  intro f g hfg
  rw [toRTHom_def, toRTHom_def, RTHom.mk_eq_mk_iff, RTFuncRel.entails_iff] at hfg
  rcases hfg with ⟨r, _, hr⟩
  ext x
  obtain ⟨s, hs⟩ := S.exists_realizer x
  obtain ⟨_, _, hgx⟩ := hr x (f x) s (mem_rel_toRTFuncRel_iff.mpr ⟨rfl, hs⟩)
  exact (mem_rel_toRTFuncRel_iff.mp hgx).1.symm

end AssemblyHom

namespace Assembly

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {S : Assembly.{u, v} A} {T : Assembly.{u, w} A}

private lemma eq_of_mem_rel_toRTObj (F : RTFuncRel (S.toRTObj A') (T.toRTObj A'))
    {x : S.carrier} {y₁ y₂ : T.carrier} {u₁ u₂ : A}
    (hu₁ : u₁ ∈ F.rel x y₁) (hu₂ : u₂ ∈ F.rel x y₂) : y₁ = y₂ :=
  let ⟨_, _, hy, _⟩ := F.singleValued hu₁ hu₂; hy

private noncomputable def ofRTFuncRelFun (F : RTFuncRel (S.toRTObj A') (T.toRTObj A'))
    (x : S.carrier) : T.carrier :=
  (F.total (x := x) ⟨rfl, (S.exists_realizer x).choose_spec⟩).choose

private noncomputable def ofRTFuncRel (F : RTFuncRel (S.toRTObj A') (T.toRTObj A')) :
    AssemblyHom A' S T where
  toFun := ofRTFuncRelFun F
  exists_tracker := by
    refine ⟨bCombApp₂ F.strictRightComb F.totalComb,
      bCombApp₂_mem F.strictRightComb_mem F.totalComb_mem, fun x s hs ↦ ?_⟩
    obtain ⟨u₀, _, hFu₀⟩ :=
      (F.total (x := x) ⟨rfl, (S.exists_realizer x).choose_spec⟩).choose_spec
    obtain ⟨y, u, hu, hFu⟩ := F.total (x := x) ⟨rfl, hs⟩
    obtain ⟨q, hq, _, hTq⟩ := F.strict_right hFu
    have hy : y = ofRTFuncRelFun F x := eq_of_mem_rel_toRTObj F hFu hFu₀
    exact ⟨q, mem_papp_bCombApp₂ hu hq, hy ▸ hTq⟩

private lemma toRTFuncRel_ofRTFuncRel_entails (F : RTFuncRel (S.toRTObj A') (T.toRTObj A')) :
    (ofRTFuncRel F).toRTFuncRel.Entails F := by
  rw [RTFuncRel.entails_iff]
  refine ⟨F.totalComb, F.totalComb_mem, fun x y s hsrel ↦ ?_⟩
  rcases AssemblyHom.mem_rel_toRTFuncRel_iff.mp hsrel with ⟨hfy, hs⟩
  obtain ⟨u₀, _, hFu₀⟩ :=
    (F.total (x := x) ⟨rfl, (S.exists_realizer x).choose_spec⟩).choose_spec
  obtain ⟨y', u, hu, hFu⟩ := F.total (x := x) ⟨rfl, hs⟩
  have hy' : y' = y := (eq_of_mem_rel_toRTObj F hFu hFu₀).trans hfy
  exact ⟨u, hu, hy' ▸ hFu⟩

/-- Extracts the unique underlying `AssemblyHom` from a morphism `ι(S) → ι(T)` in
$\mathsf{RT}(A, A')$. -/
noncomputable def ofRTHom (f : RTHom A' (S.toRTObj A') (T.toRTObj A')) : AssemblyHom A' S T :=
  RTHom.lift ofRTFuncRel
    (fun F₁ F₂ h₁₂ ↦ AssemblyHom.toRTHom_injective <| by
      rw [AssemblyHom.toRTHom_def, AssemblyHom.toRTHom_def, RTHom.mk_eq_mk_iff]
      exact ((toRTFuncRel_ofRTFuncRel_entails F₁).trans h₁₂).trans
        (toRTFuncRel_ofRTFuncRel_entails F₂).symm) f

@[simp] theorem toRTHom_ofRTHom (f : RTHom A' (S.toRTObj A') (T.toRTObj A')) :
    (ofRTHom f).toRTHom = f :=
  RTHom.ind (fun F ↦ by
    simp only [ofRTHom, RTHom.lift_mk, AssemblyHom.toRTHom_def, RTHom.mk_eq_mk_iff]
    exact toRTFuncRel_ofRTFuncRel_entails F) f

@[simp] theorem ofRTHom_toRTHom (f : AssemblyHom A' S T) : ofRTHom f.toRTHom = f :=
  AssemblyHom.toRTHom_injective (toRTHom_ofRTHom f.toRTHom)

/-- Full and faithful hom-set equivalence $\mathrm{Hom}_{\mathsf{Asm}}(S, T) \simeq
\mathrm{Hom}_{\mathsf{RT}}(\iota(S), \iota(T))$. -/
noncomputable def toRTHomEquiv (A' : ElementarySubPCA A) (S : Assembly.{u, v} A)
    (T : Assembly.{u, w} A) :
    AssemblyHom A' S T ≃ RTHom A' (S.toRTObj A') (T.toRTObj A') :=
  ⟨AssemblyHom.toRTHom, ofRTHom, ofRTHom_toRTHom, toRTHom_ofRTHom⟩

@[simp, grind =] lemma toRTHomEquiv_apply (f : AssemblyHom A' S T) :
    toRTHomEquiv A' S T f = f.toRTHom := by rfl

@[simp, grind =] lemma toRTHomEquiv_symm_apply (f : RTHom A' (S.toRTObj A') (T.toRTObj A')) :
    (toRTHomEquiv A' S T).symm f = ofRTHom f := by rfl

end Assembly

namespace AsmCat

variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- Full and faithful embedding functor $\iota : \mathsf{Asm}(A, A') \hookrightarrow
\mathsf{RT}(A, A')$. -/
@[expose] def toRTFunctor (A' : ElementarySubPCA A) : AsmCat.{u, v} A' ⥤ RTObj.{u, v} A' where
  obj X := X.toAsm.toRTObj A'
  map f := (AsmCat.hom f).toRTHom
  map_id X := AssemblyHom.toRTHom_id A' X.toAsm
  map_comp f g := AssemblyHom.toRTHom_comp (AsmCat.hom g) (AsmCat.hom f)

lemma toRTFunctor_obj (A' : ElementarySubPCA A) (X : AsmCat.{u, v} A') :
    (toRTFunctor.{u, v} A').obj X = X.toAsm.toRTObj A' := rfl

@[simp, grind =] lemma toRTFunctor_map (A' : ElementarySubPCA A) {X Y : AsmCat.{u, v} A'}
    (f : X ⟶ Y) : (toRTFunctor.{u, v} A').map f = (AsmCat.hom f).toRTHom := rfl

/-- The assembly embedding functor `AsmCat.toRTFunctor A'` is full and faithful. -/
noncomputable def toRTFunctorFullyFaithful (A' : ElementarySubPCA A) :
    (toRTFunctor.{u, v} A').FullyFaithful where
  preimage f := ConcreteCategory.ofHom (C := AsmCat.{u, v} A') (Assembly.ofRTHom f)
  map_preimage f := Assembly.toRTHom_ofRTHom f
  preimage_map f := ConcreteCategory.ext (Assembly.ofRTHom_toRTHom (AsmCat.hom f))

/-- `AsmCat.toRTFunctor A'` is a full functor. -/
instance instFullToRTFunctor (A' : ElementarySubPCA A) : (toRTFunctor.{u, v} A').Full :=
  (toRTFunctorFullyFaithful.{u, v} A').full

/-- `AsmCat.toRTFunctor A'` is a faithful functor. -/
instance instFaithfulToRTFunctor (A' : ElementarySubPCA A) : (toRTFunctor.{u, v} A').Faithful :=
  (toRTFunctorFullyFaithful.{u, v} A').faithful

end AsmCat

/-! ### Covers, subobject-classifier object $\Omega$, and `isCover_iff_epi` -/

namespace RTFuncRel

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
  {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'}

/-- A functional relation `F : RTFuncRel X Y` is a cover (realized surjection) if an element of
`A'` maps every extent realizer `q ∈ Y.extent y` to a witness `u ∈ F.rel x y` for some `x`. -/
def IsCover (F : RTFuncRel X Y) : Prop :=
  ∃ r ∈ A', ∀ (y : Y.carrier) (q : A),
    q ∈ Y.extent y → ∃ x : X.carrier, ∃ u ∈ papp r q, u ∈ F.rel x y

lemma isCover_def (F : RTFuncRel X Y) :
    F.IsCover = ∃ r ∈ A', ∀ (y : Y.carrier) (q : A),
      q ∈ Y.extent y → ∃ x : X.carrier, ∃ u ∈ papp r q, u ∈ F.rel x y := by rfl

@[simp, grind =] lemma isCover_iff {F : RTFuncRel X Y} :
    F.IsCover ↔ ∃ r ∈ A', ∀ (y : Y.carrier) (q : A),
      q ∈ Y.extent y → ∃ x : X.carrier, ∃ u ∈ papp r q, u ∈ F.rel x y := by rfl

/-- `IsCover` is invariant under entailment of functional relations. -/
theorem Entails.isCover {F G : RTFuncRel X Y} (hFG : F.Entails G) (hF : F.IsCover) :
    G.IsCover := by
  rw [RTFuncRel.entails_iff] at hFG; rw [isCover_iff] at hF ⊢
  rcases hFG with ⟨r₁, hr₁, h₁⟩; rcases hF with ⟨r₀, hr₀, h₀⟩
  refine ⟨bCombApp₂ r₁ r₀, bCombApp₂_mem hr₁ hr₀, fun y q hq ↦ ?_⟩
  obtain ⟨x, u, hu, hFu⟩ := h₀ y q hq; obtain ⟨v, hv, hGv⟩ := h₁ x y u hFu
  exact ⟨x, v, mem_papp_bCombApp₂ hu hv, hGv⟩

end RTFuncRel

namespace RTHom

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- A morphism `f : RTHom A' X Y` is a cover if its representing functional relations satisfy
`RTFuncRel.IsCover`. -/
def IsCover {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} (f : RTHom A' X Y) : Prop :=
  RTHom.lift RTFuncRel.IsCover (fun _ _ h ↦ propext ⟨h.isCover, h.symm.isCover⟩) f

@[simp, grind =] lemma isCover_mk_iff {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'}
    {F : RTFuncRel X Y} : (RTHom.mk F).IsCover ↔ F.IsCover := by
  simp only [IsCover, RTHom.lift_mk]

/-- Every identity morphism in $\mathsf{RT}(A, A')$ is a cover. -/
theorem IsCover.id (X : RTObj.{u, v} A') : (RTHom.id X).IsCover := by
  rw [RTHom.id_def, isCover_mk_iff, RTFuncRel.isCover_iff]
  exact ⟨iComb, iComb_mem A', fun x q hq ↦ ⟨x, q, by simp, RTFuncRel.mem_rel_id_iff.mpr hq⟩⟩

/-- Covers are closed under composition. -/
theorem IsCover.comp {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} {Z : RTObj.{u, z} A'}
    {g : RTHom A' Y Z} {f : RTHom A' X Y} (hg : g.IsCover) (hf : f.IsCover) :
    (g.comp f).IsCover :=
  RTHom.ind₂ (fun G F hG hF ↦ by
    rw [RTHom.comp_mk, isCover_mk_iff, RTFuncRel.isCover_iff]
    rw [isCover_mk_iff, RTFuncRel.isCover_iff] at hG hF
    rcases hG with ⟨rG, hrG, hG'⟩; rcases hF with ⟨rF, hrF, hF'⟩
    let cF := bCombApp₂ rF (bCombApp₂ G.strictLeftComb rG)
    refine ⟨pairSplitComb cF rG,
      pairSplitComb_mem (bCombApp₂_mem hrF (bCombApp₂_mem G.strictLeftComb_mem hrG)) hrG,
      fun z₀ q hq ↦ ?_⟩
    obtain ⟨y, v, hv, hGv⟩ := hG' z₀ q hq
    obtain ⟨py, hpy, hpy_mem⟩ := G.strict_left hGv
    obtain ⟨x, u, hu, hFu⟩ := hF' y py hpy_mem
    refine ⟨x, pair u v,
      mem_papp_pairSplitComb (mem_papp_bCombApp₂ (mem_papp_bCombApp₂ hv hpy) hu) hv, ?_⟩
    rw [RTFuncRel.mem_rel_comp_iff]
    exact ⟨y, ⟨u, by simp, hFu⟩, ⟨v, by simp, hGv⟩⟩) g f hg hf

/-- If `g.comp f` is a cover, then `g` is a cover. -/
theorem IsCover.of_comp {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} {Z : RTObj.{u, z} A'}
    {g : RTHom A' Y Z} {f : RTHom A' X Y} (hgf : (g.comp f).IsCover) : g.IsCover :=
  RTHom.ind₂ (fun G F hGF ↦ by
    rw [RTHom.comp_mk, isCover_mk_iff, RTFuncRel.isCover_iff] at hGF
    rw [isCover_mk_iff, RTFuncRel.isCover_iff]
    rcases hGF with ⟨r, hr, hGF'⟩
    refine ⟨bCombApp₂ sndComb r, bCombApp₂_mem (sndComb_mem A') hr, fun z₀ q hq ↦ ?_⟩
    obtain ⟨_, d, hd, hd_mem⟩ := hGF' z₀ q hq
    rcases RTFuncRel.mem_rel_comp_iff.mp hd_mem with ⟨y, _, ⟨v, hv, hGv⟩⟩
    exact ⟨y, v, mem_papp_bCombApp₂ hd hv, hGv⟩) g f hgf

/-- Right-cancellation property of covers across arbitrary universe levels. -/
theorem IsCover.cancel_right {X : RTObj.{u, v} A'} {Y : RTObj.{u, w} A'} {Z : RTObj.{u, z} A'}
    {f : RTHom A' X Y} (hf : f.IsCover) {g₁ g₂ : RTHom A' Y Z}
    (heq : g₁.comp f = g₂.comp f) : g₁ = g₂ :=
  RTHom.ind₃ (fun F G₁ G₂ hF hEq ↦ by
    rw [isCover_mk_iff, RTFuncRel.isCover_iff] at hF
    rw [RTHom.comp_mk, RTHom.comp_mk, RTHom.mk_eq_mk_iff, RTFuncRel.entails_iff] at hEq
    rw [RTHom.mk_eq_mk_iff, RTFuncRel.entails_iff]
    rcases hF with ⟨rCov, hrCov, hCov⟩; rcases hEq with ⟨rEq, hrEq, hGF⟩
    let tU : PCATerm A 1 := .app (.const rCov) (.app (.const G₁.strictLeftComb) (.var 0))
    let tD : PCATerm A 1 := .app (.const rEq) (.app (.app (.const pairComb) tU) (.var 0))
    have htU : tU.ConstsIn A' := ⟨hrCov, G₁.strictLeftComb_mem, trivial⟩
    have htD : tD.ConstsIn A' := ⟨hrEq, ⟨pairComb_mem A', htU⟩, trivial⟩
    refine ⟨abst₁ (.app (.app (.app (.const G₂.extensionalComb)
      (.app (.app (.const F.singleValuedComb) (.app (.const fstComb) tD)) tU))
      (.app (.const G₁.strictRightComb) (.var 0))) (.app (.const sndComb) tD)),
      abst₁_mem ⟨⟨⟨G₂.extensionalComb_mem, ⟨F.singleValuedComb_mem, fstComb_mem A', htD⟩, htU⟩,
        G₁.strictRightComb_mem, trivial⟩, sndComb_mem A', htD⟩,
      fun y z₀ v₁ hv₁ ↦ ?_⟩
    obtain ⟨qy, hqy, hqy_mem⟩ := G₁.strict_left hv₁
    obtain ⟨x, u, hu, hFu⟩ := hCov y qy hqy_mem
    have hcomp₁ : pair u v₁ ∈ (G₁.comp F).rel x z₀ :=
      RTFuncRel.mem_rel_comp_iff.mpr ⟨y, ⟨u, by simp, hFu⟩, ⟨v₁, by simp, hv₁⟩⟩
    obtain ⟨d, hd, hd_mem⟩ := hGF x z₀ (pair u v₁) hcomp₁
    rcases RTFuncRel.mem_rel_comp_iff.mp hd_mem with ⟨y', ⟨u', hu', hFu'⟩, ⟨v₂, hv₂, hGv₂⟩⟩
    obtain ⟨pyy, hpyy, hpyy_mem⟩ := F.singleValued hFu' hFu
    obtain ⟨qz, hqz, hqz_mem⟩ := G₁.strict_right hv₁
    obtain ⟨v₂', hv₂', hGv₂'⟩ := G₂.extensional hpyy_mem hqz_mem hGv₂
    have eU := mem_eval_capp _ (mem_eval_capp _ (mem_ev₁_0 v₁) hqy) hu
    have eD := mem_eval_capp _ (mem_eval_pair_term eU (mem_ev₁_0 v₁)) hd
    exact ⟨v₂', mem_papp_abst₁ (mem_eval_capp₃ _
      (mem_eval_capp₂ _ (mem_eval_capp _ eD hu') eU hpyy)
      (mem_eval_capp _ (mem_ev₁_0 v₁) hqz) (mem_eval_capp _ eD hv₂) hv₂'), hGv₂'⟩)
    f g₁ g₂ hf heq

/-- Every cover in `RTObj.{u, v} A'` is a categorical epimorphism. -/
theorem IsCover.epi {X Y : RTObj.{u, v} A'} {f : X ⟶ Y} (hf : RTHom.IsCover f) : Epi f :=
  ⟨fun _ _ h ↦ hf.cancel_right h⟩

end RTHom

section SubobjectClassifier

/-- Subobject-classifier object $\Omega$ in `RTObj.{u, max u v} A'`, with carrier
`ULift.{v} (Set A)` and bi-implication realizability predicate. -/
@[expose] def omegaRTObj.{u', v'} {A : Type u'} [PartialCombinatoryAlgebra A]
    (A' : ElementarySubPCA A) : RTObj.{u', max u' v'} A' where
  carrier := ULift.{v'} (Set A)
  eqRel P Q := {r : A |
    (∃ r₁ ∈ papp fstComb r, ∀ a ∈ P.down, ∃ b ∈ papp r₁ a, b ∈ Q.down) ∧
    (∃ r₂ ∈ papp sndComb r, ∀ b ∈ Q.down, ∃ a ∈ papp r₂ b, a ∈ P.down)}
  exists_symm := by
    refine ⟨pairSplitComb sndComb fstComb, pairSplitComb_mem (sndComb_mem A') (fstComb_mem A'),
      fun _ _ _ ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ ↦ ?_⟩
    exact ⟨pair r₂ r₁, mem_papp_pairSplitComb hr₂ hr₁, ⟨r₂, by simp, h₂⟩, ⟨r₁, by simp, h₁⟩⟩
  exists_trans := by
    refine ⟨abst₂ (.app (.app (.const pairComb)
      (.app (.app (.const bComb) (.app (.const fstComb) (.var 1)))
        (.app (.const fstComb) (.var 0))))
      (.app (.app (.const bComb) (.app (.const sndComb) (.var 0)))
        (.app (.const sndComb) (.var 1)))),
      abst₂_mem ⟨⟨pairComb_mem A', ⟨bComb_mem A', fstComb_mem A', trivial⟩,
        fstComb_mem A', trivial⟩, ⟨bComb_mem A', sndComb_mem A', trivial⟩,
        sndComb_mem A', trivial⟩,
      fun _ _ _ r s ⟨⟨r₁, hr₁, hPQ⟩, ⟨r₂, hr₂, hQP⟩⟩ ⟨⟨s₁, hs₁, hQR⟩, ⟨s₂, hs₂, hRQ⟩⟩ ↦ ?_⟩
    refine ⟨pair (bCombApp₂ s₁ r₁) (bCombApp₂ r₂ s₂), mem_papp₂_abst₂ (mem_eval_pair_term
      (mem_eval_capp₂ _ (mem_eval_capp _ (mem_ev₂_1 r s) hs₁)
        (mem_eval_capp _ (mem_ev₂_0 r s) hr₁) (by simp))
      (mem_eval_capp₂ _ (mem_eval_capp _ (mem_ev₂_0 r s) hr₂)
        (mem_eval_capp _ (mem_ev₂_1 r s) hs₂) (by simp))),
      ⟨bCombApp₂ s₁ r₁, by simp, fun a ha ↦ ?_⟩, ⟨bCombApp₂ r₂ s₂, by simp, fun c hc ↦ ?_⟩⟩
    · obtain ⟨b, hb, hbQ⟩ := hPQ a ha; obtain ⟨c, hc, hcR⟩ := hQR b hbQ
      exact ⟨c, mem_papp_bCombApp₂ hb hc, hcR⟩
    · obtain ⟨b, hb, hbQ⟩ := hRQ c hc; obtain ⟨a, ha, haP⟩ := hQP b hbQ
      exact ⟨a, mem_papp_bCombApp₂ hb ha, haP⟩

private lemma pair_iComb_mem_omega_extent {A : Type u} [PartialCombinatoryAlgebra A]
    {A' : ElementarySubPCA A} (P : ULift.{v} (Set A)) :
    pair iComb iComb ∈ (omegaRTObj.{u, v} A').extent P :=
  ⟨⟨iComb, by simp, fun a ha ↦ ⟨a, by simp, ha⟩⟩, ⟨iComb, by simp, fun a ha ↦ ⟨a, by simp, ha⟩⟩⟩

private noncomputable def charFuncRel.{u', v', w'} {A : Type u'} [PartialCombinatoryAlgebra A]
    {A' : ElementarySubPCA A} {Y : RTObj.{u', w'} A'}
    (φ : Y.carrier → Set A) {rφ : A} (hrφ_mem : rφ ∈ A')
    (hrφ : ∀ (y y' : Y.carrier) (q a : A),
      q ∈ Y.eqRel y y' → a ∈ φ y → ∃ b ∈ papp₂ rφ q a, b ∈ φ y') :
    RTFuncRel Y (omegaRTObj.{u', v'} A') where
  rel y P := {d : A | (∃ q ∈ papp fstComb d, q ∈ Y.extent y) ∧
    (∃ e ∈ papp sndComb d, e ∈ (omegaRTObj.{u', v'} A').eqRel (ULift.up (φ y)) P)}
  exists_strict_left := ⟨fstComb, fstComb_mem A', fun _ _ _ ⟨hq, _⟩ ↦ hq⟩
  exists_strict_right := ⟨bCombApp₂ (omegaRTObj.{u', v'} A').extentRightComb sndComb,
    bCombApp₂_mem (omegaRTObj.{u', v'} A').extentRightComb_mem (sndComb_mem A'),
    fun _ _ _ ⟨_, ⟨e, he, heP⟩⟩ ↦
      let ⟨q, hq, hqP⟩ := (omegaRTObj.{u', v'} A').extent_right_of_eqRel heP
      ⟨q, mem_papp_bCombApp₂ he hq, hqP⟩⟩
  exists_extensional := by
    let Ω := omegaRTObj.{u', v'} A'
    let tE₀ : PCATerm A 3 := .app (.app (.const pairComb)
      (.app (.const (etaExpand₂ rφ)) (.app (.const Y.symmComb) (.var 0))))
      (.app (.const (etaExpand₂ rφ)) (.var 0))
    have htE₀ : tE₀.ConstsIn A' :=
      ⟨⟨pairComb_mem A', etaExpand₂_mem hrφ_mem, Y.symmComb_mem, trivial⟩,
        etaExpand₂_mem hrφ_mem, trivial⟩
    refine ⟨abst₃ (.app (.app (.const pairComb) (.app (.const Y.extentRightComb) (.var 0)))
      (.app (.app (.const Ω.transComb)
        (.app (.app (.const Ω.transComb) tE₀) (.app (.const sndComb) (.var 2)))) (.var 1))),
      abst₃_mem ⟨⟨pairComb_mem A', Y.extentRightComb_mem, trivial⟩,
        ⟨Ω.transComb_mem, ⟨Ω.transComb_mem, htE₀⟩, sndComb_mem A', trivial⟩, trivial⟩,
      fun y y' _ _ q ePP d hq hePP ⟨_, ⟨e, he, he_mem⟩⟩ ↦ ?_⟩
    obtain ⟨qy', hqy', hqy'_mem⟩ := Y.extent_right_of_eqRel hq
    obtain ⟨qsym, hqsym, hqsym_mem⟩ := Y.symm_eqRel hq
    obtain ⟨f₁, hf₁⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ rφ qsym)
    obtain ⟨f₂, hf₂⟩ := Part.dom_iff_mem.mp (dom_papp_etaExpand₂ rφ q)
    have he₀ : pair f₁ f₂ ∈ Ω.eqRel (ULift.up (φ y')) (ULift.up (φ y)) := by
      refine ⟨⟨f₁, by simp, fun a ha ↦ ?_⟩, ⟨f₂, by simp, fun a ha ↦ ?_⟩⟩
      · obtain ⟨b, hb, hb_mem⟩ := hrφ y' y qsym a hqsym_mem ha
        have hb' := mem_papp₂_etaExpand₂ hb
        rw [papp₂_def, Part.eq_some_iff.mpr hf₁, Part.bind_some] at hb'; exact ⟨b, hb', hb_mem⟩
      · obtain ⟨b, hb, hb_mem⟩ := hrφ y y' q a hq ha
        have hb' := mem_papp₂_etaExpand₂ hb
        rw [papp₂_def, Part.eq_some_iff.mpr hf₂, Part.bind_some] at hb'; exact ⟨b, hb', hb_mem⟩
    obtain ⟨m, hm, hm_mem⟩ := Ω.trans_eqRel he₀ he_mem
    obtain ⟨e', he', he'_mem⟩ := Ω.trans_eqRel hm_mem hePP
    have eE₀ := mem_eval_pair_term
      (mem_eval_capp _ (mem_eval_capp _ (mem_ev₃_0 q ePP d) hqsym) hf₁)
      (mem_eval_capp _ (mem_ev₃_0 q ePP d) hf₂)
    exact ⟨pair qy' e', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp _ (mem_ev₃_0 q ePP d) hqy')
      (mem_eval_capp₂ _ (mem_eval_capp₂ _ eE₀ (mem_eval_capp _ (mem_ev₃_2 q ePP d) he) hm)
        (mem_ev₃_1 q ePP d) he')),
      ⟨qy', by simp, hqy'_mem⟩, ⟨e', by simp, he'_mem⟩⟩
  exists_singleValued := ⟨sndTransSymmComb (omegaRTObj.{u', v'} A').symmComb
    (omegaRTObj.{u', v'} A').transComb,
    sndTransSymmComb_mem (omegaRTObj.{u', v'} A').symmComb_mem
      (omegaRTObj.{u', v'} A').transComb_mem,
    fun _ _ _ _ _ ⟨_, ⟨e₁, he₁, h₁⟩⟩ ⟨_, ⟨e₂, he₂, h₂⟩⟩ ↦ by
      obtain ⟨e₁', he₁', h₁'⟩ := (omegaRTObj.{u', v'} A').symm_eqRel h₁
      obtain ⟨d, hd, hd_mem⟩ := (omegaRTObj.{u', v'} A').trans_eqRel h₁' h₂
      exact ⟨d, mem_papp₂_sndTransSymmComb he₁ he₂ he₁' hd, hd_mem⟩⟩
  exists_total := by
    have hii : pair (iComb : A) iComb ∈ A' := pair_mem (iComb_mem A') (iComb_mem A')
    exact ⟨pairSplitComb iComb (kApp (pair iComb iComb)),
      pairSplitComb_mem (iComb_mem A') (A'.kApp_mem hii), fun y q hq ↦
        ⟨ULift.up (φ y), pair q (pair iComb iComb),
          mem_papp_pairSplitComb (by simp) (by simp),
          ⟨q, by simp, hq⟩, ⟨pair iComb iComb, by simp, pair_iComb_mem_omega_extent _⟩⟩⟩

private noncomputable def trueCharFuncRel.{u', v', w'} {A : Type u'} [PartialCombinatoryAlgebra A]
    {A' : ElementarySubPCA A} (Y : RTObj.{u', w'} A') :
    RTFuncRel Y (omegaRTObj.{u', v'} A') :=
  charFuncRel.{u', v', w'} Y.extent (rφ := abst₂ (.app (.const Y.extentRightComb) (.var 0)))
    (abst₂_mem ⟨Y.extentRightComb_mem, trivial⟩) (fun _ _ q a hq _ ↦ by
      obtain ⟨b, hb, hb_mem⟩ := Y.extent_right_of_eqRel hq
      exact ⟨b, mem_papp₂_abst₂ (mem_eval_capp _ (mem_ev₂_0 q a) hb), hb_mem⟩)

private noncomputable def imCharFuncRel.{u', v', w', z'} {A : Type u'}
    [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
    {X : RTObj.{u', z'} A'} {Y : RTObj.{u', w'} A'}
    (F : RTFuncRel X Y) : RTFuncRel Y (omegaRTObj.{u', v'} A') :=
  charFuncRel.{u', v', w'} (fun y ↦ {u : A | ∃ x : X.carrier, u ∈ F.rel x y})
    (rφ := abst₂ (.app (.app (.app (.const F.extensionalComb)
      (.app (.const F.strictLeftComb) (.var 1))) (.var 0)) (.var 1)))
    (abst₂_mem ⟨⟨⟨F.extensionalComb_mem, F.strictLeftComb_mem, trivial⟩, trivial⟩, trivial⟩)
    (fun _ _ q u hq ⟨x, hFu⟩ ↦ by
      obtain ⟨px, hpx, hpx_mem⟩ := F.strict_left hFu
      obtain ⟨u', hu', hFu'⟩ := F.extensional hpx_mem hq hFu
      exact ⟨u', mem_papp₂_abst₂ (mem_eval_capp₃ _
        (mem_eval_capp _ (mem_ev₂_1 q u) hpx) (mem_ev₂_0 q u) (mem_ev₂_1 q u) hu'), ⟨x, hFu'⟩⟩)

private lemma trueChar_comp_entails_imChar_comp.{u', v', w', z'} {A : Type u'}
    [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}
    {X : RTObj.{u', z'} A'} {Y : RTObj.{u', w'} A'} (F : RTFuncRel X Y) :
    ((trueCharFuncRel.{u', v', w'} Y).comp F).Entails ((imCharFuncRel.{u', v', w', z'} F).comp F) :=
  by
  rw [RTFuncRel.entails_iff]
  let Ω := omegaRTObj.{u', v'} A'
  let tU : PCATerm A 1 := .app (.const fstComb) (.var 0)
  let tV : PCATerm A 1 := .app (.const sndComb) (.var 0)
  let tE₀ : PCATerm A 1 := .app (.app (.const pairComb) (.const F.strictRightComb))
    (.app (.const kComb) tU)
  have htU : tU.ConstsIn A' := ⟨fstComb_mem A', trivial⟩
  have htV : tV.ConstsIn A' := ⟨sndComb_mem A', trivial⟩
  refine ⟨abst₁ (.app (.app (.const pairComb) tU) (.app (.app (.const pairComb)
    (.app (.const fstComb) tV)) (.app (.app (.const Ω.transComb) tE₀) (.app (.const sndComb) tV)))),
    abst₁_mem ⟨⟨pairComb_mem A', htU⟩, ⟨pairComb_mem A', fstComb_mem A', htV⟩,
      ⟨Ω.transComb_mem, ⟨pairComb_mem A', F.strictRightComb_mem⟩, A'.kComb_mem, htU⟩,
      sndComb_mem A', htV⟩,
    fun x P d hd ↦ ?_⟩
  rcases RTFuncRel.mem_rel_comp_iff.mp hd with
    ⟨y, ⟨u, hu, hFu⟩, ⟨v, hv, ⟨q, hq, hqy⟩, ⟨e, he, heP⟩⟩⟩
  have he₀ : pair F.strictRightComb (kApp u) ∈
      Ω.eqRel (ULift.up {u' : A | ∃ x' : X.carrier, u' ∈ F.rel x' y})
        (ULift.up (Y.extent y)) :=
    ⟨⟨F.strictRightComb, by simp, fun u' ⟨_, hFu'⟩ ↦ F.strict_right hFu'⟩,
      ⟨kApp u, by simp, fun _ _ ↦ ⟨u, by simp, ⟨x, hFu⟩⟩⟩⟩
  obtain ⟨e', he', he'P⟩ := Ω.trans_eqRel he₀ heP
  have eU := mem_eval_capp _ (mem_ev₁_0 d) hu
  have eV := mem_eval_capp _ (mem_ev₁_0 d) hv
  have eSR : F.strictRightComb ∈ (PCATerm.const F.strictRightComb).eval ![d] := Part.mem_some _
  have eKU : kApp u ∈ ((PCATerm.const kComb).app tU).eval ![d] := mem_eval_capp kComb eU (by simp)
  have eE₀ := mem_eval_pair_term eSR eKU
  refine ⟨pair u (pair q e'), mem_papp_abst₁ (mem_eval_pair_term eU
    (mem_eval_pair_term (mem_eval_capp _ eV hq)
      (mem_eval_capp₂ _ eE₀ (mem_eval_capp _ eV he) he'))), ?_⟩
  rw [RTFuncRel.mem_rel_comp_iff]
  exact ⟨y, ⟨u, by simp, hFu⟩, ⟨pair q e', by simp, ⟨q, by simp, hqy⟩, ⟨e', by simp, he'P⟩⟩⟩

namespace RTHom

variable {A : Type u} [PartialCombinatoryAlgebra A]

/-- In `RTObj.{u, max u v} A'`, every categorical epimorphism is a cover, proved by classifying
the relational image against `omegaRTObj`. -/
theorem isCover_of_epi {A' : ElementarySubPCA A} {X Y : RTObj.{u, max u v} A'}
    {f : X ⟶ Y} [hf : Epi f] : RTHom.IsCover f := by
  obtain ⟨F, rfl⟩ : ∃ F : RTFuncRel X Y, (RTHom.mk F : X ⟶ Y) = f := RTHom.ind (fun F ↦ ⟨F, rfl⟩) f
  rw [isCover_mk_iff, RTFuncRel.isCover_iff]
  let tHom : Y ⟶ omegaRTObj.{u, v} A' := RTHom.mk (trueCharFuncRel.{u, v, max u v} Y)
  let iHom : Y ⟶ omegaRTObj.{u, v} A' := RTHom.mk (imCharFuncRel.{u, v, max u v, max u v} F)
  have hcomp : (RTHom.mk F : X ⟶ Y) ≫ tHom = (RTHom.mk F : X ⟶ Y) ≫ iHom := by
    rw [RTObj.cat_comp_eq, RTObj.cat_comp_eq, RTHom.comp_mk, RTHom.comp_mk, RTHom.mk_eq_mk_iff]
    exact trueChar_comp_entails_imChar_comp.{u, v, max u v, max u v} F
  have hEq : tHom = iHom := (cancel_epi (RTHom.mk F : X ⟶ Y)).mp hcomp
  rw [RTHom.mk_eq_mk_iff, RTFuncRel.entails_iff] at hEq
  rcases hEq with ⟨r₀, hr₀, hEnt⟩
  have hii : pair (iComb : A) iComb ∈ A' := pair_mem (iComb_mem A') (iComb_mem A')
  let tD : PCATerm A 1 := .app (.const r₀)
    (.app (.app (.const pairComb) (.var 0)) (.const (pair iComb iComb)))
  refine ⟨abst₁ (.app (.app (.const sndComb) (.app (.const sndComb) tD)) (.var 0)),
    abst₁_mem ⟨⟨sndComb_mem A', sndComb_mem A', hr₀, ⟨pairComb_mem A', trivial⟩, hii⟩, trivial⟩,
    fun y q hqy ↦ ?_⟩
  obtain ⟨d, hd, _, ⟨e, he, _, ⟨r₂, hr₂, hImp⟩⟩⟩ :=
    hEnt y (ULift.up (Y.extent y)) (pair q (pair iComb iComb))
      ⟨⟨q, by simp, hqy⟩, ⟨pair iComb iComb, by simp, pair_iComb_mem_omega_extent _⟩⟩
  obtain ⟨u, hu, x, hFu⟩ := hImp q hqy
  have eII : pair (iComb : A) iComb ∈ (PCATerm.const (pair iComb iComb)).eval ![q] :=
    Part.mem_some _
  have eD := mem_eval_capp r₀ (mem_eval_pair_term (mem_ev₁_0 q) eII) hd
  exact ⟨x, u, mem_papp_abst₁ (mem_eval_app
    (mem_eval_capp _ (mem_eval_capp _ eD he) hr₂) (mem_ev₁_0 q) hu), hFu⟩

/-- In `RTObj.{u, max u v} A'`, a morphism is a cover if and only if it is an epimorphism. -/
theorem isCover_iff_epi {A' : ElementarySubPCA A} {X Y : RTObj.{u, max u v} A'}
    {f : X ⟶ Y} : RTHom.IsCover f ↔ Epi f :=
  ⟨IsCover.epi, fun h ↦ isCover_of_epi (hf := h)⟩

end RTHom

end SubobjectClassifier

/-! ### Canonical partitioned covers -/

namespace RTObj

variable {A : Type u} [PartialCombinatoryAlgebra A] {A' : ElementarySubPCA A}

/-- Canonical partitioned assembly $\widehat{X}$ covering `X : RTObj.{u, v} A'`, with carrier
`{(x, p) : X.carrier × A // p ∈ X.extent x}` and unique realizer `p` for `(x, p)`. -/
@[expose] def partCoverAsm (X : RTObj.{u, v} A') : Assembly.{u, max u v} A where
  carrier := {xp : X.carrier × A // xp.2 ∈ X.extent xp.1}
  Realizes r xp := r = xp.val.2
  exists_realizer xp := ⟨xp.val.2, rfl⟩

@[simp, grind =] lemma realizes_partCoverAsm_iff {X : RTObj.{u, v} A'}
    {r : A} {xp : X.partCoverAsm.carrier} :
    X.partCoverAsm.Realizes r xp ↔ r = xp.val.2 := Iff.rfl

/-- `X.partCoverAsm` is a partitioned assembly. -/
theorem isPartitioned_partCoverAsm (X : RTObj.{u, v} A') : X.partCoverAsm.IsPartitioned :=
  fun _ _ _ hr hs ↦ hr.trans hs.symm

@[simp, grind =] lemma realizerOf_partCoverAsm (X : RTObj.{u, v} A')
    (xp : X.partCoverAsm.carrier) :
    X.isPartitioned_partCoverAsm.realizerOf xp = xp.val.2 :=
  (X.isPartitioned_partCoverAsm.eq_realizerOf rfl).symm

private def partCoverFuncRel (X : RTObj.{u, v} A') :
    RTFuncRel (X.partCoverAsm.toRTObj A') X where
  rel xp x := {u : A | (∃ r ∈ papp fstComb u, r = xp.val.2) ∧
    (∃ q ∈ papp sndComb u, q ∈ X.eqRel xp.val.1 x)}
  exists_strict_left := ⟨fstComb, fstComb_mem A', fun _ _ _ ⟨⟨r, hr, hreq⟩, _⟩ ↦
    ⟨r, hr, rfl, hreq⟩⟩
  exists_strict_right := ⟨bCombApp₂ X.extentRightComb sndComb,
    bCombApp₂_mem X.extentRightComb_mem (sndComb_mem A'),
    fun _ _ _ ⟨_, ⟨q, hq, hqx⟩⟩ ↦
      let ⟨q', hq', hq'x⟩ := X.extent_right_of_eqRel hqx
      ⟨q', mem_papp_bCombApp₂ hq hq', hq'x⟩⟩
  exists_extensional := by
    refine ⟨abst₃ (.app (.app (.const pairComb) (.app (.const fstComb) (.var 2)))
      (.app (.app (.const X.transComb) (.app (.const sndComb) (.var 2))) (.var 1))),
      abst₃_mem ⟨⟨pairComb_mem A', fstComb_mem A', trivial⟩,
        ⟨X.transComb_mem, sndComb_mem A', trivial⟩, trivial⟩,
      fun _ _ _ _ p q u ⟨hxp, _⟩ hxx' ⟨⟨r, hr, hreq⟩, ⟨s, hs, hsx⟩⟩ ↦ ?_⟩
    subst hxp; obtain ⟨s', hs', hs'x'⟩ := X.trans_eqRel hsx hxx'
    exact ⟨pair r s', mem_papp₃_abst₃ (mem_eval_pair_term
      (mem_eval_capp _ (mem_ev₃_2 p q u) hr)
      (mem_eval_capp₂ _ (mem_eval_capp _ (mem_ev₃_2 p q u) hs) (mem_ev₃_1 p q u) hs')),
      ⟨r, by simp, hreq⟩, ⟨s', by simp, hs'x'⟩⟩
  exists_singleValued := ⟨sndTransSymmComb X.symmComb X.transComb,
    sndTransSymmComb_mem X.symmComb_mem X.transComb_mem,
    fun _ _ _ _ _ ⟨_, ⟨q₁, hq₁, hx₁⟩⟩ ⟨_, ⟨q₂, hq₂, hx₂⟩⟩ ↦ by
      obtain ⟨q₁', hq₁', hx₁'⟩ := X.symm_eqRel hx₁
      obtain ⟨d, hd, hxd⟩ := X.trans_eqRel hx₁' hx₂
      exact ⟨d, mem_papp₂_sndTransSymmComb hq₁ hq₂ hq₁' hd, hxd⟩⟩
  exists_total := ⟨pairSplitComb iComb iComb,
    pairSplitComb_mem (iComb_mem A') (iComb_mem A'),
    fun xp r ⟨_, hr⟩ ↦ ⟨xp.val.1, pair r r, mem_papp_pairSplitComb (by simp) (by simp),
      ⟨r, by simp, hr⟩, ⟨r, by simp, hr.symm ▸ xp.property⟩⟩⟩

/-- Canonical morphism $\varepsilon_X : \iota(\widehat{X}) \to X$ in $\mathsf{RT}(A, A')$. -/
def partCoverHom (X : RTObj.{u, v} A') : RTHom A' (X.partCoverAsm.toRTObj A') X :=
  RTHom.mk X.partCoverFuncRel

private lemma partCoverHom_def (X : RTObj.{u, v} A') :
    X.partCoverHom = RTHom.mk X.partCoverFuncRel := by rfl

/-- For every `X : RTObj.{u, v} A'`, the canonical morphism `X.partCoverHom` from the partitioned
assembly `X.partCoverAsm` is a cover. -/
theorem isCover_partCoverHom (X : RTObj.{u, v} A') : X.partCoverHom.IsCover := by
  rw [partCoverHom_def, RTHom.isCover_mk_iff, RTFuncRel.isCover_iff]
  exact ⟨pairSplitComb iComb iComb, pairSplitComb_mem (iComb_mem A') (iComb_mem A'),
    fun x q hq ↦ ⟨⟨(x, q), hq⟩, pair q q, mem_papp_pairSplitComb (by simp) (by simp),
      ⟨q, by simp, rfl⟩, ⟨q, by simp, hq⟩⟩⟩

end RTObj

end Realizability
end
