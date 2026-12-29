{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Table
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.HoldsImage
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Run
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Answer
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.RegisterSigop
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Relation
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.TopOperandOwned
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Words
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Sim.Step.FoldCall._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Defs
d_Defs_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.LF∙
d_LF'8729'_24 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_24 ~v0 ~v1 ~v2 = du_LF'8729'_24
du_LF'8729'_24 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_24
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Sim.Step.FoldCall._.LTm
d_LTm_26 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_26 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig
d_Sig_30 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Tm
d_Tm_34 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig.info
d_info_46 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_46 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig.sA
d_sA_48 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_48 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sig.sB
d_sB_50 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_50 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.monoidFold?
d_monoidFold'63'_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_monoidFold'63'_140 v0 ~v1 ~v2 = du_monoidFold'63'_140 v0
du_monoidFold'63'_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_monoidFold'63'_140 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.GenAt
d_GenAt_144 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.LIST
d_LIST_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_146 ~v0 ~v1 ~v2 = du_LIST_146
du_LIST_146 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_146
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Sim.Step.FoldCall._.NAT
d_NAT_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_NAT_148 ~v0 ~v1 ~v2 = du_NAT_148
du_NAT_148 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_NAT_148
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig
d_BSig_166 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Codeᴵ
d_Code'7477'_172 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Insᴵ
d_Ins'7477'_174 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Key
d_Key_178 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig.cod
d_cod_380 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_380 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_cod_1040 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig.dom
d_dom_382 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_382 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_dom_1038 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.BSig.top
d_top_384 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_top_384 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_top_1036 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.MonoidFold
d_MonoidFold_421 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Ret
d_Ret_524 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Slots
d_Slots_542 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Stk
d_Stk_544 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.allK
d_allK_582 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allK_582 ~v0 ~v1 ~v2 = du_allK_582
du_allK_582 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allK_582
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
-- Once.LinCore.VCode.Sim.Step.FoldCall._.univ
d_univ_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_univ_722 v0 ~v1 v2 = du_univ_722 v0 v2
du_univ_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
du_univ_722 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.ProgramW.ncty
d_ncty_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_1004 v0 ~v1 v2 = du_ncty_1004 v0 v2
du_ncty_1004 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_1004 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
      (coe v1) v2 v3 v4 v5 v7 v8 v9
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Id
d_Id_1040 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Id_1040 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.MV
d_MV_1042 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.wsz
d_wsz_1056 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_1056 ~v0 ~v1 ~v2 = du_wsz_1056
du_wsz_1056 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_1056 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Sim.Step.FoldCall._.cnt
d_cnt_1080 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_cnt_1080 ~v0 ~v1 ~v2 = du_cnt_1080
du_cnt_1080 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_cnt_1080
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH
d_InvH_1084 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-above
d_i'45'above_1090 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'above_1090 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-exact
d_i'45'exact_1092 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'exact_1092 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-le1
d_i'45'le1_1094 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_i'45'le1_1094 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'le1_2736 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-sees
d_i'45'sees_1096 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'sees_1096 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'sees_2748
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-seesR
d_i'45'seesR_1098 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'seesR_1098 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'seesR_2750
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.InvH.i-ser
d_i'45'ser_1100 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'ser_1100 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Rel.W
d_W_1120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  ()
d_W_1120 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun
d_VFun_1174 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState
d_VState_1186 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.findFn
d_findFn_1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_findFn_1200 ~v0 ~v1 ~v2 = du_findFn_1200
du_findFn_1200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_findFn_1200 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1022 v5 v6
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.stepsS
d_stepsS_1210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_stepsS_1210 ~v0 ~v1 ~v2 = du_stepsS_1210
du_stepsS_1210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_stepsS_1210 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1286 v0 v2 v3 v4
      v5 v6 v7
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.blocks
d_blocks_1232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.code
d_code_1234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_1234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1088 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.env
d_env_1236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_1236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.frame
d_frame_1238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> Integer
d_frame_1238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.stack
d_stack_1240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046]
d_stack_1240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Machine.VState.vmem
d_vmem_1242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_vmem_1242 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.Mem
d_Mem_1250 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.gets
d_gets_1268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_1268 ~v0 ~v1 ~v2 = du_gets_1268
du_gets_1268 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_1268 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 v4 v5
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.outOf
d_outOf_1286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_1286 ~v0 ~v1 ~v2 = du_outOf_1286
du_outOf_1286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_1286 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_outOf_384 v4
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.run
d_run_1302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_run_1302 ~v0 ~v1 ~v2 = du_run_1302
du_run_1302 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
du_run_1302 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_358 v0 v4 v5
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.sets
d_sets_1306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_1306 ~v0 ~v1 ~v2 = du_sets_1306
du_sets_1306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_1306 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_sets_306 v2 v4 v5 v6
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.Mem.alloc
d_alloc_1336 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_1336 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Step.Mem.loc
d_loc_1338 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_1338 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.blocks
d_blocks_1342 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1342 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.entry
d_entry_1344 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_1344 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.frame
d_frame_1346 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_1346 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.name
d_name_1348 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_1348 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.params
d_params_1350 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_1350 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.VFun.retw
d_retw_1352 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_1352 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.muLay
d_muLay_1424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2488
d_muLay_1424 ~v0 ~v1 ~v2 = du_muLay_1424
du_muLay_1424 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2488
du_muLay_1424
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2496
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Lowering.monoidFoldFun
d_monoidFoldFun_1696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_monoidFoldFun_1696 ~v0 ~v1 ~v2 = du_monoidFoldFun_1696
du_monoidFoldFun_1696 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_monoidFoldFun_1696 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_5756
      v2 v3 v4 v5
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Sh
d_Sh_1869 a0 a1 a2 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Cfg
d_Cfg_1871 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.idx
d_idx_3112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_idx_3112 ~v0 ~v1 ~v2 = du_idx_3112
du_idx_3112 ::
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_idx_3112 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Lower.du_idx_844 v2 v3
-- Once.LinCore.VCode.Sim.Step.FoldCall._.nameOf
d_nameOf_3114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameOf_3114 ~v0 ~v1 ~v2 = du_nameOf_3114
du_nameOf_3114 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameOf_3114 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814
-- Once.LinCore.VCode.Sim.Step.FoldCall._.FoldR
d_FoldR_3118 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall._.elems
d_elems_3120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [AgdaAny]
d_elems_3120 ~v0 ~v1 ~v2 = du_elems_3120
du_elems_3120 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [AgdaAny]
du_elems_3120 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_elems_1044
      v1
-- Once.LinCore.VCode.Sim.Step.FoldCall._.genV
d_genV_3122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> Integer
d_genV_3122 v0 ~v1 ~v2 = du_genV_3122 v0
du_genV_3122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> Integer
du_genV_3122 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_genV_1072
      (coe v0) v1 v3 v4
-- Once.LinCore.VCode.Sim.Step.FoldCall._.nels
d_nels_3124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [Integer]
d_nels_3124 v0 ~v1 ~v2 = du_nels_3124 v0
du_nels_3124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> [Integer]
du_nels_3124 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_nels_1056
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall._.IL
d_IL_3138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_IL_3138 ~v0 ~v1 ~v2 = du_IL_3138
du_IL_3138 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_IL_3138
  = coe MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_IL_1504
-- Once.LinCore.VCode.Sim.Step.FoldCall._.ids
d_ids_3140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_ids_3140 ~v0 ~v1 ~v2 = du_ids_3140
du_ids_3140 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_ids_3140 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510 v1
-- Once.LinCore.VCode.Sim.Step.FoldCall._.Inj
d_Inj_3146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) -> ()
d_Inj_3146 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall._.isOp
d_isOp_3150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_isOp_3150 ~v0 ~v1 ~v2 = du_isOp_3150
du_isOp_3150 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_isOp_3150 v0
  = coe MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Table.du_isOp_42
-- Once.LinCore.VCode.Sim.Step.FoldCall.fold-bits
d_fold'45'bits_3164 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fold'45'bits_3164 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.U
d_U_3220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_U_3220 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_U_3220 v0 v2 v4 v5 v6
du_U_3220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
du_U_3220 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
      (coe v1) (coe v2) (coe v3)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.ncty
d_ncty_3224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_3224 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_ncty_3224 v0 v2 v4 v5 v6
du_ncty_3224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_3224 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
         (coe v1) (coe v2) (coe v3)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.monoidFoldFun
d_monoidFoldFun_3228 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_monoidFoldFun_3228 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                     ~v11
  = du_monoidFoldFun_3228
du_monoidFoldFun_3228 ::
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_monoidFoldFun_3228
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_5756
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep
d_FrameKeep_3232 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.T₀
d_T'8320'_3236 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_T'8320'_3236 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_T'8320'_3236
du_T'8320'_3236 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
du_T'8320'_3236
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_5574
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated
d_VRelated_3238 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
                a15 a16 a17 a18
  = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-frame
d_k'45'frame_3250 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5832 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'frame_3250 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-free
d_k'45'free_3252 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5832 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'free_3252 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-next
d_k'45'next_3254 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5832 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_k'45'next_3254 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_k'45'next_5860
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-saved
d_k'45'saved_3256 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5832 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'saved_3256 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-slots
d_k'45'slots_3258 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5832 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'slots_3258 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.FrameKeep.k-stack
d_k'45'stack_3260 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_5832 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'stack_3260 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-here
d_v'45'here_3264 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  AgdaAny
d_v'45'here_3264 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'here_6022
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-kr
d_v'45'kr_3266 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_KR_5622
d_v'45'kr_3266 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'kr_6024
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-pt
d_v'45'pt_3268 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VPnt_5534
d_v'45'pt_3268 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'pt_6020
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-run
d_v'45'run_3270 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_v'45'run_3270 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VRelated.v-θ
d_v'45'θ_3272 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_v'45'θ_3272 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_6018 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.W
d_W_3276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  ()
d_W_3276 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Mem
d_Mem_3282 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.gets
d_gets_3286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_3286 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_gets_3286
du_gets_3286 ::
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_3286
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.outOf
d_outOf_3288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_3288 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_outOf_3288
du_outOf_3288 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_3288
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_outOf_384
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.run
d_run_3290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_run_3290 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_run_3290 v3
du_run_3290 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
du_run_3290 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_358 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.sets
d_sets_3294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_3294 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_sets_3294
du_sets_3294 ::
  (Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_3294
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_sets_306
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Mem.alloc
d_alloc_3298 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_3298 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Mem.loc
d_loc_3300 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_3300 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState
d_VState_3304 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.findFn
d_findFn_3308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_findFn_3308 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_findFn_3308
du_findFn_3308 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_findFn_3308
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1022
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.stepsS
d_stepsS_3310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_stepsS_3310 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11
  = du_stepsS_3310 v3 v7 v8
du_stepsS_3310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_stepsS_3310 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1286 (coe v0)
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v1)
      (coe v2)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.blocks
d_blocks_3316 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_3316 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.code
d_code_3318 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_3318 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1088 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.env
d_env_3320 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_3320 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.frame
d_frame_3322 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> Integer
d_frame_3322 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.stack
d_stack_3324 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046]
d_stack_3324 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VState.vmem
d_vmem_3326 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_vmem_3326 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.RegAns.RegX
d_RegX_3338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 -> ()
d_RegX_3338 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.RegAns.rAns
d_rAns_3340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rAns_3340 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_rAns_3340 v3
du_rAns_3340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rAns_3340 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.RegisterSigop.du_rAns_412
      (coe v0) v2 v3
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.RegX
d_RegX_3364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 -> ()
d_RegX_3364 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.rAns
d_rAns_3366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rAns_3366 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_rAns_3366 v3
du_rAns_3366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rAns_3366 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.RegisterSigop.du_rAns_412
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.bitsF
d_bitsF_3370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer
d_bitsF_3370 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_bitsF_3370 v3
du_bitsF_3370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> Integer
du_bitsF_3370 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_bitsF_86 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.fromℤ
d_fromℤ_3374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer -> Integer
d_fromℤ_3374 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_fromℤ_3374 v3
du_fromℤ_3374 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> Integer
du_fromℤ_3374 v0
  = coe
      MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_bitsF_86 (coe v0))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells
d_Cells_3378 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed
d_Freed_3382 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept
d_Kept_3386 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.LSegG
d_LSegG_3390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> ()
d_LSegG_3390 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.argsOf
d_argsOf_3392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  () -> Bool -> AgdaAny -> AgdaAny -> [AgdaAny]
d_argsOf_3392 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_argsOf_3392
du_argsOf_3392 :: () -> Bool -> AgdaAny -> AgdaAny -> [AgdaAny]
du_argsOf_3392 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_argsOf_2812 v1
      v2 v3
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.genW
d_genW_3394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_genW_3394 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_genW_3394
du_genW_3394 ::
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_genW_3394
  = coe MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_genW_2978
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-below
d_c'45'below_3400 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_c'45'below_3400 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'below_4046
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-live
d_c'45'live_3402 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_c'45'live_3402 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'live_4038
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-pos
d_c'45'pos_3404 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_c'45'pos_3404 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'pos_4040
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Cells.c-uniq
d_c'45'uniq_3406 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_c'45'uniq_3406 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_c'45'uniq_4042
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-M
d_f'45'M_3410 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  Integer -> Bool
d_f'45'M_3410 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.d_f'45'M_4098
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-M-miss
d_f'45'M'45'miss_3412 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'M'45'miss_3412 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-al
d_f'45'al_3414 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'al_3414 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-hit
d_f'45'hit_3416 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'hit_3416 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-hlt
d_f'45'hlt_3418 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'hlt_3418 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-log
d_f'45'log_3420 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'log_3420 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Freed.f-miss
d_f'45'miss_3422 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'miss_3422 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-al
d_k'45'al_3426 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'al_3426 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-flt
d_k'45'flt_3428 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'flt_3428 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-heap
d_k'45'heap_3430 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'heap_3430 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-hlt
d_k'45'hlt_3432 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'hlt_3432 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-lft
d_k'45'lft_3434 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'lft_3434 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Kept.k-log
d_k'45'log_3436 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'log_3436 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.heads
d_heads_3444 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_heads_3444 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
  = du_heads_3444 v9
du_heads_3444 ::
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_heads_3444 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_heads_1698
      (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.litOf
d_litOf_3458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_litOf_3458 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_litOf_3458
du_litOf_3458 ::
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_litOf_3458
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_litOf_2750
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Call.Answer
d_Answer_3462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Sum.Base.T__'8846'__30) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852) ->
  (Integer -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_Answer_3462 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_Answer_3462 v3
du_Answer_3462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Sum.Base.T__'8846'__30) ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny -> AgdaAny -> AgdaAny) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852) ->
  (Integer -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_Answer_3462 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
               v15 v16 v17 v18 v19 v20 v21 v22 v23
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_Answer_3752
      (coe v0) v1 v2 v4 v10 v15 v23
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.lit
d_lit_3468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_lit_3468 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_lit_3468
du_lit_3468 ::
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_lit_3468
  = coe MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Answer.du_lit_880
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.VV
d_VV_3542 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
  = ()
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.place
d_place_3544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_place_3544 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_place_3544
du_place_3544 ::
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_place_3544
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1612
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.Tr
d_Tr_3590 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> ()
d_Tr_3590 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.IntW
d_IntW_3592 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_IntW_3592 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.rint
d_rint_3604 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rint_3604 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            ~v13 v14 ~v15 ~v16 ~v17 v18 v19
  = du_rint_3604 v3 v14 v18 v19
du_rint_3604 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rint_3604 v0 v1 v2 v3
  = if coe v1
      then coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_op'45'int_198
             (coe v0) (coe v2) (coe v3)
      else coe
             MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_op'45'int_198
             (coe v0) (coe v3) (coe v2)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch
d_MonoidArch_3634 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
data T_MonoidArch_3634
  = C_constructor_3740 (MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
                        MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
                        Bool ->
                        Integer ->
                        MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
                        MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                        MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                        MAlonzo.Code.Data.Sum.Base.T__'8846'__30)
                       (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
                        AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.rx
d_rx_3696 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rx_3696 v0
  = case coe v0 of
      C_constructor_3740 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.litW
d_litW_3700 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_litW_3700 v0
  = case coe v0 of
      C_constructor_3740 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.lit-out
d_lit'45'out_3708 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'out_3708 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.lit-kept
d_lit'45'kept_3716 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852
d_lit'45'kept_3716 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.lit-int
d_lit'45'int_3720 ::
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'int_3720 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.w-int
d_w'45'int_3724 ::
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'int_3724 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.bits
d_bits_3726 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bits_3726 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.ilit
d_ilit_3730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ilit_3730 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
            v13
  = du_ilit_3730 v3 v13
du_ilit_3730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ilit_3730 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Op.du_bitsF_86 (coe v0))
         (coe v1))
      erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.MonoidArch.iw
d_iw_3736 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_iw_3736 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          v13
  = du_iw_3736 v13
du_iw_3736 :: Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_iw_3736 v0
  = coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.serials-place
d_serials'45'place_3746 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_serials'45'place_3746 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS.ids-all
d_ids'45'all_3764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ids'45'all_3764 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  v12 v13
  = du_ids'45'all_3764 v12 v13
du_ids'45'all_3764 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_ids'45'all_3764 v0 v1
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510
         (coe v1))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids'45'cnt_1920
         (coe v0) (coe v1))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.bits
d_bits_3778 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bits_3778 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ilit
d_ilit_3780 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ilit_3780 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_ilit_3780 v3
du_ilit_3780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ilit_3780 v0 = coe du_ilit_3730 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.iw
d_iw_3782 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_iw_3782 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
  = du_iw_3782
du_iw_3782 :: Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_iw_3782 = coe du_iw_3736
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.lit-int
d_lit'45'int_3784 ::
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'int_3784 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.lit-kept
d_lit'45'kept_3786 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2852
d_lit'45'kept_3786 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.lit-out
d_lit'45'out_3788 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'out_3788 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.litW
d_litW_3790 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_litW_3790 v0 = coe d_litW_3700 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.rx
d_rx_3792 ::
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rx_3792 v0 = coe d_rx_3696 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.w-int
d_w'45'int_3794 ::
  T_MonoidArch_3634 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'int_3794 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.gen-int
d_gen'45'int_3802 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_gen'45'int_3802 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 v13 ~v14 v15 v16
  = du_gen'45'int_3802 v3 v13 v15 v16
du_gen'45'int_3802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_gen'45'int_3802 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_at'45'head_980
        -> coe du_iw_3736 (coe v3)
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_at'45'lit_986
        -> case coe v1 of
             MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v6
               -> coe du_ilit_3730 (coe v0) (coe v6)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.gen-lit
d_gen'45'lit_3818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gen'45'lit_3818 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.heads-int
d_heads'45'int_3834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_heads'45'int_3834 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                    ~v11 ~v12 v13 ~v14 v15 v16
  = du_heads'45'int_3834 v3 v13 v15 v16
du_heads'45'int_3834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_heads'45'int_3834 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.LinCore.Core.Values.C_mmu_1016 v5 v6
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.Core.Values.C_minl_1002 v9
               -> coe
                    seq (coe v9)
                    (coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50)
             MAlonzo.Code.Once.LinCore.Core.Values.C_minr_1008 v9
               -> case coe v9 of
                    MAlonzo.Code.Once.LinCore.Core.Values.C_mpair_996 v12 v13
                      -> case coe v12 of
                           MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v15
                             -> coe
                                  MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                                  (coe du_gen'45'int_3802 (coe v0) (coe v1) (coe v2) (coe v15))
                                  (coe du_heads'45'int_3834 (coe v0) (coe v1) (coe v2) (coe v13))
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.heads-lit
d_heads'45'lit_3856 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_heads'45'lit_3856 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.srcs-int
d_srcs'45'int_3876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  [AgdaAny] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_srcs'45'int_3876 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                   ~v12 v13 ~v14 v15 v16
  = du_srcs'45'int_3876 v3 v13 v15 v16
du_srcs'45'int_3876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  [AgdaAny] -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_srcs'45'int_3876 v0 v1 v2 v3
  = case coe v3 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v4 v5
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
             (coe du_gen'45'int_3802 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe du_srcs'45'int_3876 (coe v0) (coe v1) (coe v2) (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.srcs-lit
d_srcs'45'lit_3894 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  [AgdaAny] -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_srcs'45'lit_3894 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain
d_OChain_3926 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              a16 a17 a18 a19 a20 a21 a22 a23
  = ()
data T_OChain_3926
  = C_constructor_4010 MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
                       [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
                       [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] AgdaAny
                       MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                       MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
                       ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
                        (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                         MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
                         MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
                        (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
                        (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
                         MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
                        MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.xw
d_xw_3980 ::
  T_OChain_3926 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_xw_3980 v0
  = case coe v0 of
      C_constructor_4010 v1 v3 v4 v5 v6 v8 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.split
d_split_3982 ::
  T_OChain_3926 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_split_3982 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.hs
d_hs_3984 ::
  T_OChain_3926 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_hs_3984 v0
  = case coe v0 of
      C_constructor_4010 v1 v3 v4 v5 v6 v8 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.nodes
d_nodes_3986 ::
  T_OChain_3926 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_nodes_3986 v0
  = case coe v0 of
      C_constructor_4010 v1 v3 v4 v5 v6 v8 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.seg
d_seg_3988 :: T_OChain_3926 -> AgdaAny
d_seg_3988 v0
  = case coe v0 of
      C_constructor_4010 v1 v3 v4 v5 v6 v8 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.ints
d_ints_3990 ::
  T_OChain_3926 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_ints_3990 v0
  = case coe v0 of
      C_constructor_4010 v1 v3 v4 v5 v6 v8 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.lits
d_lits_3992 ::
  T_OChain_3926 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lits_3992 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.counted
d_counted_3996 ::
  T_OChain_3926 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_counted_3996 v0
  = case coe v0 of
      C_constructor_4010 v1 v3 v4 v5 v6 v8 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OChain.cells
d_cells_4008 ::
  T_OChain_3926 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016
d_cells_4008 v0
  = case coe v0 of
      C_constructor_4010 v1 v3 v4 v5 v6 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.own-call
d_own'45'call_4082 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_own'45'call_4082 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13
                   ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
                   ~v29 v30 v31 v32 v33 v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42 ~v43
                   ~v44 v45 v46
  = du_own'45'call_4082
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v19 v22 v23
      v24 v26 v28 v30 v31 v32 v33 v34 v37 v38 v45 v46
du_own'45'call_4082 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_own'45'call_4082 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30
  = let v31
          = coe
              du_CR_4268 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
              (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
              (coe v13) (coe v14) (coe v15) (coe v16) (coe v17) (coe v18)
              (coe v19) (coe v20) (coe v21) (coe v22) (coe v23) (coe v24)
              (coe v25) (coe v27) (coe v29) in
    coe
      (case coe v31 of
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v32 v33
           -> case coe v33 of
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v34 v35
                  -> case coe v35 of
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v36 v37
                         -> case coe v37 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v38 v39
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v32)
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                        (coe
                                           du_σ'8242'_4302 (coe v0) (coe v2) (coe v4) (coe v5)
                                           (coe v6) (coe v9) (coe v13) (coe v14) (coe v15) (coe v16)
                                           (coe v17) (coe v18) (coe v19) (coe v20) (coe v21)
                                           (coe v26) (coe v27) (coe v34))
                                        (coe
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                 (coe
                                                    du_REL_4308 (coe v0) (coe v2) (coe v4) (coe v5)
                                                    (coe v6) (coe v9) (coe v13) (coe v14) (coe v15)
                                                    (coe v16) (coe v17) (coe v18) (coe v19)
                                                    (coe v20) (coe v21) (coe v26) (coe v27)
                                                    (coe v28) (coe v29) (coe v30) (coe v34))
                                                 erased)
                                              (coe
                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                                 (coe
                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                    (coe
                                                       MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_fk_5874
                                                       (coe v21))
                                                    (coe v39))))))
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.θ
d_θ_4142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_θ_4142 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
         ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
         ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38
         ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_θ_4142 v37
du_θ_4142 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_θ_4142 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_6018 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.AC
d_AC_4144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.T_AtCall_3746
d_AC_4144 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 ~v45 ~v46
  = du_AC_4144 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_AC_4144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.T_AtCall_3746
du_AC_4144 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.du_at'45'call_3928
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.C_ow'45'int_3714)
      (coe v14)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.aE
d_aE_4148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> [Integer]
d_aE_4148 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 ~v45 ~v46
  = du_aE_4148 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_aE_4148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  [Integer]
du_aE_4148 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_aE_3842
      (coe
         du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.aV
d_aV_4150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> [Integer]
d_aV_4150 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 ~v45 ~v46
  = du_aV_4150 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_aV_4150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  [Integer]
du_aV_4150 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_aV_3844
      (coe
         du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.g
d_g_4166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_g_4166 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
         ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
         ~v42 ~v43 ~v44 ~v45 ~v46
  = du_g_4166 v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_g_4166 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_g_4166 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_g_3836
      (coe
         du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OffE′
d_OffE'8242'_4182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> [Integer] -> ()
d_OffE'8242'_4182 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OffS′
d_OffS'8242'_4186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> [Integer] -> ()
d_OffS'8242'_4186 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OffR′
d_OffR'8242'_4190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> [Integer] -> ()
d_OffR'8242'_4190 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.wE
d_wE_4194 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> Integer
d_wE_4194 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
          ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38
          ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_wE_4194 v16
du_wE_4194 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wE_4194 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826 (coe v0)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.wC
d_wC_4196 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> Integer
d_wC_4196 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
          ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38
          ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_wC_4196 v15
du_wC_4196 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 -> Integer
du_wC_4196 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.d_cellW_2502
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2496
         (coe v0))
      (coe
         MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
         (coe
            MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200 (coe v0)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v0))))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.F
d_F_4198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_F_4198 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
         ~v29 v30 v31 v32 v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41 ~v42
         ~v43 ~v44 ~v45 ~v46
  = du_F_4198
      v0 v2 v4 v5 v6 v15 v16 v17 v18 v19 v22 v23 v24 v26 v28 v30 v31 v32
      v33 v37
du_F_4198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_F_4198 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
          v17 v18 v19
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_5756
      (coe
         MAlonzo.Code.Once.LinCore.Lower.du_idx_844
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
            (coe
               MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
               (coe v1) (coe v2) (coe v3)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v4)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_κ'8712'_3838
            (coe
               du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v19))))
      (coe du_wE_4194 (coe v6)) (coe du_wC_4196 (coe v5))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.C_mfold_852
         (coe v15) (coe v16) (coe v17) (coe v18))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.rx′
d_rx'8242'_4206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rx'8242'_4206 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 v8 ~v9 ~v10 ~v11 v12
                ~v13 ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27
                v28 ~v29 v30 v31 v32 v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
                ~v42 ~v43 ~v44 ~v45 ~v46 v47 v48 v49 v50 v51 ~v52 ~v53
  = du_rx'8242'_4206
      v0 v2 v4 v5 v6 v8 v12 v15 v16 v17 v18 v19 v22 v23 v24 v26 v28 v30
      v31 v32 v33 v37 v47 v48 v49 v50 v51
du_rx'8242'_4206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_rx'8242'_4206 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26
  = coe
      d_rx_3696 v6 erased v19 v20
      (coe
         v5
         (coe
            du_F_4198 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
            (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13) (coe v14)
            (coe v15) (coe v16) (coe v17) (coe v18) (coe v19) (coe v20)
            (coe v21)))
      v22 v23 v24 erased v25 v26 erased erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.rint′
d_rint'8242'_4226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rint'8242'_4226 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24
                  ~v25 ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 v33 ~v34 ~v35 ~v36 ~v37
                  ~v38 ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46 ~v47 ~v48
  = du_rint'8242'_4226 v3 v33
du_rint'8242'_4226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rint'8242'_4226 v0 v1 = coe du_rint_3604 (coe v0) (coe v1)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.fF
d_fF_4232 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fF_4232 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._._.Answer
d_Answer_4238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_Answer_4238 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
              ~v26 ~v27 ~v28 ~v29 v30 ~v31 v32 v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39
              ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46
  = du_Answer_4238 v3 v12 v30 v32 v33
du_Answer_4238 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_MonoidArch_3634 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_Answer_4238 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_Answer_3752
      (coe v0) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.du_unitLit_14)
      (coe d_litW_3700 (coe v1)) (coe v2)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.wsE
d_wsE_4242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_wsE_4242 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
           ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
           ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
           ~v42 ~v43 ~v44 ~v45 ~v46
  = du_wsE_4242
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37
du_wsE_4242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_wsE_4242 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_argE_3852
         (coe
            du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.CH
d_CH_4244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> T_OChain_3926
d_CH_4244 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 v45 ~v46
  = du_CH_4244
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v45
du_CH_4244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  T_OChain_3926
du_CH_4244 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      v15
      (MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_6018
         (coe v14))
      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v13))))
      (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v13)))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_argV_3854
            (coe
               du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
               (coe v13) (coe v14))))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_argV_3854
               (coe
                  du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                  (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
                  (coe v13) (coe v14)))))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.xw
d_xw_4246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_xw_4246 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 v45 ~v46
  = du_xw_4246
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v45
du_xw_4246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_xw_4246 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      d_xw_3980
      (coe
         du_CH_4244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
         (coe v13) (coe v14) (coe v15))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.gA
d_gA_4248 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gA_4248 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.eX′
d_eX'8242'_4252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eX'8242'_4252 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.eX
d_eX_4258 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eX_4258 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.is
d_is_4264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_is_4264 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
          ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
          ~v42 ~v43 ~v44 v45 ~v46
  = du_is_4264
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v45
du_is_4264 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_is_4264 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1612
         (coe du_θ_4142 (coe v14)))
      (coe
         d_nodes_3986
         (coe
            du_CH_4244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14) (coe v15)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.CL
d_CL_4266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016
d_CL_4266 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 v25 v26 ~v27 v28 v29
          ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42 ~v43
          ~v44 v45 ~v46
  = du_CL_4266
      v0 v2 v4 v5 v6 v15 v16 v17 v18 v19 v22 v23 v24 v25 v26 v28 v29 v37
      v38 v45
du_CL_4266 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Cells_4016
du_CL_4266 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18 v19
  = coe
      d_cells_4008
      (coe
         du_CH_4244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
         (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v14)
         (coe v15) (coe v17) (coe v19))
      v16 erased
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.TopOperandOwned.du_top'45'le_1140
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v5))
         (coe v13))
      (MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'le1_2736
         (coe v18))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.CR
d_CR_4268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_CR_4268 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13 ~v14 v15
          v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28 ~v29 v30
          v31 v32 v33 ~v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41 ~v42 ~v43 ~v44
          v45 ~v46
  = du_CR_4268
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v19 v22 v23
      v24 v26 v28 v30 v31 v32 v33 v37 v45
du_CR_4268 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_CR_4268 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
           v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Function.du_callRun_3784
      (coe v0) (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
         (coe v2) (coe v4) (coe v5)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
         (coe v2) (coe v4) (coe v5) (coe v6)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
            (coe v2) (coe v4) (coe v5)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182)
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v6)))
      (coe v9) (coe v7) (coe v8) (coe v10) (coe v24) (coe v25)
      (coe du_wE_4194 (coe v13))
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.du_unitLit_14)
      (coe v23)
      (coe
         du_F_4198 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v12)
         (coe v13) (coe v14) (coe v15) (coe v16) (coe v17) (coe v18)
         (coe v19) (coe v20) (coe v21) (coe v22) (coe v23) (coe v24)
         (coe v25) (coe v26))
      (\ v28 v29 v30 v31 v32 v33 v34 ->
         coe
           du_rx'8242'_4206 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6)
           (coe v8) (coe v11) (coe v12) (coe v13) (coe v14) (coe v15)
           (coe v16) (coe v17) (coe v18) (coe v19) (coe v20) (coe v21)
           (coe v22) (coe v23) (coe v24) (coe v25) (coe v26) v28 v29 v30 v31
           v32)
      (\ v28 v29 -> coe du_rint'8242'_4226 (coe v3) (coe v25))
      (coe d_litW_3700 (coe v11)) (coe du_ilit_3730 (coe v3))
      (coe du_wC_4196 (coe v12)) (coe v22)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v21))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v21))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_cK_3848
         (coe
            du_AC_4144 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v21))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v21))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v21))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_c_3846
         (coe
            du_AC_4144 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26)))
      (coe
         MAlonzo.Code.Data.List.Base.du__'43''43'__32
         (coe
            du_wsE_4242 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               du_xw_4246 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
               (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
               (coe v20) (coe v21) (coe v26) (coe v27))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         d_hs_3984
         (coe
            du_CH_4244 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26) (coe v27)))
      (coe
         du_is_4264 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
         (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
         (coe v20) (coe v21) (coe v26) (coe v27))
      (coe
         du_xw_4246 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
         (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
         (coe v20) (coe v21) (coe v26) (coe v27))
      erased
      (coe
         d_ints_3990
         (coe
            du_CH_4244 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26) (coe v27)))
      (coe
         d_seg_3988
         (coe
            du_CH_4244 (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v13)
            (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
            (coe v20) (coe v21) (coe v26) (coe v27)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.KFREE
d_KFREE_4276 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_KFREE_4276 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.SP
d_SP_4292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_SP_4292 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.OFF
d_OFF_4294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_OFF_4294 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
           ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
           ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42
           ~v43 ~v44 v45 ~v46
  = du_OFF_4294
      v0 v2 v4 v5 v6 v16 v17 v18 v19 v22 v23 v24 v26 v28 v37 v38 v45
du_OFF_4294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_OFF_4294 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.TopOperandOwned.du_off'45'top_1040
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v5) (coe v6))
      (coe v7) (coe v11) (coe v12) (coe v10) (coe v15)
      (coe
         d_nodes_3986
         (coe
            du_CH_4244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14) (coe v16)))
      (coe
         d_counted_3996
         (coe
            du_CH_4244 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12)
            (coe v13) (coe v14) (coe v16)))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ANS
d_ANS_4300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ANS_4300 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.σ′
d_σ'8242'_4302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_σ'8242'_4302 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
               ~v13 ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27
               v28 ~v29 ~v30 ~v31 ~v32 ~v33 v34 ~v35 ~v36 v37 ~v38 ~v39 ~v40 ~v41
               ~v42 ~v43 ~v44 ~v45 ~v46 v47
  = du_σ'8242'_4302
      v0 v2 v4 v5 v6 v9 v16 v17 v18 v19 v22 v23 v24 v26 v28 v34 v37 v47
du_σ'8242'_4302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_σ'8242'_4302 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
                v15 v16 v17
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v14))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v14))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_cK_3848
         (coe
            du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
            (coe v14) (coe v16)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Syntax.du_set_296
         (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796)
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v14))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_c_3846
            (coe
               du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v16)))
         (coe
            v5 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) v15))
      (coe v17)
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v14))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.REL
d_REL_4308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992
d_REL_4308 v0 ~v1 v2 ~v3 v4 v5 v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
           ~v14 ~v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 ~v25 v26 ~v27 v28
           ~v29 ~v30 ~v31 ~v32 ~v33 v34 ~v35 ~v36 v37 v38 ~v39 ~v40 ~v41 ~v42
           ~v43 ~v44 v45 v46 v47 ~v48
  = du_REL_4308
      v0 v2 v4 v5 v6 v9 v16 v17 v18 v19 v22 v23 v24 v26 v28 v34 v37 v38
      v45 v46 v47
du_REL_4308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992
du_REL_4308 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15
            v16 v17 v18 v19 v20
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.CallPoint.d_after_3868
      (coe
         du_AC_4144 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
         (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
         (coe v14) (coe v16))
      (coe MAlonzo.Code.Once.LinCore.Core.Values.C_mbase_1012 v15)
      (coe
         v5 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50) v15)
      (\ v21 ->
         coe MAlonzo.Code.Once.LinCore.VCode.Sim.Words.C_vbase_1670)
      v20
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_serials_3838
         (coe
            du_is_4264 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
            (coe v14) (coe v16) (coe v18)))
      v19 erased
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_OFF_4294 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
            (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
            (coe v14) (coe v16) (coe v17) (coe v18)))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               du_OFF_4294 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v16) (coe v17) (coe v18))))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               du_OFF_4294 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
               (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v12) (coe v13)
               (coe v14) (coe v16) (coe v17) (coe v18))))
      erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.REL-θ
d_REL'45'θ_4318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  ((MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
   [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
   MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
   T_OChain_3926) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Freed_4056 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_REL'45'θ_4318 = erased
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.sum-call
d_sum'45'call_4400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sum'45'call_4400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13
                   ~v14 v15 v16 v17 v18 v19 ~v20 ~v21 v22 v23 v24 v25 v26 ~v27 v28
                   ~v29 v30 v31 v32 v33 v34 v35 v36 ~v37 ~v38 ~v39 ~v40 v41 ~v42
  = du_sum'45'call_4400
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v19 v22 v23
      v24 v25 v26 v28 v30 v31 v32 v33 v34 v35 v36 v41
du_sum'45'call_4400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sum'45'call_4400 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30
  = coe
      du_own'45'call_4082 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
         (coe v16))
      (coe v12) (coe v13) (coe v14) (coe v15) (coe v17) (coe v18)
      (coe v19) (coe v21) (coe v22) (coe v23) (coe v24) (coe v25)
      (coe v26) (coe v27) (coe v28) (coe v29)
      (\ v31 v32 v33 v34 v35 ->
         coe
           du_ch_4436 (coe v3) (coe v9) (coe v16) (coe v20) (coe v24)
           (coe v30) v31 v35)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ch
d_ch_4436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3926
d_ch_4436 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 ~v16 ~v17 ~v18 v19 ~v20 ~v21 ~v22 ~v23 ~v24 v25 ~v26 ~v27
          ~v28 ~v29 ~v30 v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 ~v40 v41
          ~v42 v43 ~v44 ~v45 ~v46 v47
  = du_ch_4436 v3 v9 v19 v25 v31 v41 v43 v47
du_ch_4436 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.T_GenAt_978 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3926
du_ch_4436 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      C_constructor_4010
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'lseg_1722
            (coe v6) (coe v3) (coe v7)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_heads_1698
         (coe v1) (coe v2) (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510
         (coe v3))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.du_lseg'45'g_2392
         (coe v4)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_heads_1698
            (coe v1) (coe v2) (coe v3))
         (coe
            MAlonzo.Code.Data.List.Base.du_map_22
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Sim.Words.du_place_1612 (coe v6))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ids_1510
               (coe v3)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'lseg_1722
                  (coe v6) (coe v3) (coe v7)))))
      (coe du_heads'45'int_3834 (coe v0) (coe v4) (coe v5) (coe v3))
      (coe du_ids'45'all_3764 (coe v2) (coe v3))
      (\ v8 v9 v10 v11 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_cells'45'of_2174
           (coe v2) (coe v3) (coe v10) (coe v7))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.nat-call
d_nat'45'call_4510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_nat'45'call_4510 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 ~v13
                   ~v14 v15 v16 v17 v18 ~v19 ~v20 v21 v22 v23 v24 v25 ~v26 v27 ~v28
                   v29 v30 v31 v32 v33 v34 v35 ~v36 ~v37 ~v38 ~v39 ~v40
  = du_nat'45'call_4510
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v15 v16 v17 v18 v21 v22 v23
      v24 v25 v27 v29 v30 v31 v32 v33 v34 v35
du_nat'45'call_4510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_nat'45'call_4510 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28
  = coe
      du_own'45'call_4082 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098)
      (coe v12) (coe v13) (coe v14) (coe v15) (coe v16) (coe v17)
      (coe v18) (coe v20) (coe v21) (coe v22)
      (coe
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20
         (coe v23))
      (coe v24) (coe v25) (coe v26) (coe v27) (coe v28)
      (\ v29 v30 v31 v32 v33 ->
         coe
           du_ch_4542 (coe v0) (coe v3) (coe v9) (coe v19) (coe v23) v29 v33)
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._._.ch
d_ch_4542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_MonoidArch_3634 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_5992 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3926
d_ch_4542 v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 v24 ~v25 ~v26
          ~v27 ~v28 ~v29 v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39
          ~v40 v41 ~v42 ~v43 ~v44 v45
  = du_ch_4542 v0 v3 v9 v24 v30 v41 v45
du_ch_4542 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Words.T_VV_1622 ->
  T_OChain_3926
du_ch_4542 v0 v1 v2 v3 v4 v5 v6
  = coe
      C_constructor_4010
      (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'nseg_1770
            (coe v5) (coe v3) (coe v6)))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe v2 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_nels_1056
            (coe v0) (coe v4) (coe v3)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_nids_1522
         (coe v3))
      (MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_vv'45'nseg_1770
               (coe v5) (coe v3) (coe v6))))
      (coe
         du_srcs'45'int_3876 (coe v1)
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20
            (coe v4))
         (coe
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_at'45'lit_986)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.du_nels_1056
            (coe v0) (coe v4) (coe v3)))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_nids_1522
            (coe v3))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_nids'45'cnt_2230
            (coe v3)))
      (\ v7 v8 v9 v10 ->
         coe
           MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Segment.du_ncells'45'of_2258
           (coe v3) (coe v9) (coe v6))
-- Once.LinCore.VCode.Sim.Step.FoldCall.SS._.OneW
d_OneW_37969 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
