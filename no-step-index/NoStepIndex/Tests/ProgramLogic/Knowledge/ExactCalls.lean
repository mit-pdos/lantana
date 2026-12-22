module

public import NoStepIndex.Extensions.ProgramLogic.WeakestPre.Exact
public import NoStepIndex.Tests.ProgramLogic.Knowledge.Ambient

/-! # Closing a specification by triples against the target alone

The operation of `Tests/ProgramLogic/Knowledge/Ambient.lean`, closed with the exact rule for
triples: its implementation is an ordinary weakest precondition (`incr_wp`), with no step against
the joined specification, and under every ambient library. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.ProgramLogic.Knowledge.ExactCalls
open Iris BI Iris.ProgramLogic
open Ordinals (Ordinal)
open Iris.HeapLang (Exp Val)
open HeapLangNotation
open Tests.ProgramLogic.Knowledge.Ambient (incrSpec incr incr_wp client client_spec)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

theorem incr_close (J : CallSpec B GF Exp Val) :
    pwpConf β d (incrSpec incr ∪ J) ⊥ ≤ pwpConf β d J ⊥ :=
  CallSpec.pwpConf_triples_le_iff_target.2 fun n _ => incr_wp n

theorem client_closed (J : CallSpec B GF Exp Val) :
    ⊢ pwp β d J ⊥ E (client incr) (fun v => iprop(⌜v = hl_val(#4)⌝)) :=
  (client_spec incr).trans <| (gwp_mono_callSpec CallSpec.le_union_left).trans
    (incr_close J (E, client incr, _))

end Tests.ProgramLogic.Knowledge.ExactCalls
end NoStepIndex

end
