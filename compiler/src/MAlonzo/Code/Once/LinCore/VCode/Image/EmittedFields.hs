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

module MAlonzo.Code.Once.LinCore.VCode.Image.EmittedFields where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.FnCall
import qualified MAlonzo.Code.Once.CCC.Machine.FrameFree
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Machine.Z90ZeroFlag
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Check.Soundness
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts
import qualified MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type

-- Once.LinCore.VCode.Image.EmittedFields._.VBlock
d_VBlock_18 a0 a1 a2 = ()
-- Once.LinCore.VCode.Image.EmittedFields._.VFun
d_VFun_22 a0 a1 a2 = ()
-- Once.LinCore.VCode.Image.EmittedFields._.VIns
d_VIns_26 a0 a1 a2 = ()
-- Once.LinCore.VCode.Image.EmittedFields._.VBlock.body
d_body_56 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_56 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VBlock.params
d_params_58 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_58 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VFun.arms
d_arms_62 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_62 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VFun.blocks
d_blocks_64 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_64 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VFun.entry
d_entry_66 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_66 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VFun.frame
d_frame_68 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_68 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VFun.name
d_name_70 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_70 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VFun.params
d_params_72 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_72 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.VFun.retw
d_retw_74 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_74 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.callI
d_callI_132 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_callI_132 ~v0 ~v1 = du_callI_132
du_callI_132 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_callI_132
  = coe MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callI_1604
-- Once.LinCore.VCode.Image.EmittedFields._.callOK
d_callOK_134 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] -> [Integer] -> Bool
d_callOK_134 ~v0 ~v1 = du_callOK_134
du_callOK_134 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] -> [Integer] -> Bool
du_callOK_134
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callOK_1592
-- Once.LinCore.VCode.Image.EmittedFields._.callsC
d_callsC_136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
d_callsC_136 ~v0 ~v1 = du_callsC_136
du_callsC_136 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Bool
du_callsC_136
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callsC_1626
-- Once.LinCore.VCode.Image.EmittedFields._.callsF
d_callsF_138 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
d_callsF_138 ~v0 ~v1 = du_callsF_138
du_callsF_138 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Bool
du_callsF_138
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_callsF_1658
-- Once.LinCore.VCode.Image.EmittedFields._.lookupF
d_lookupF_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_lookupF_140 ~v0 ~v1 = du_lookupF_140
du_lookupF_140 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_lookupF_140
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_lookupF_1266
-- Once.LinCore.VCode.Image.EmittedFields._.AllC
d_AllC_146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_AllC_146 = erased
-- Once.LinCore.VCode.Image.EmittedFields._.AllF
d_AllF_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> ()
d_AllF_148 = erased
-- Once.LinCore.VCode.Image.EmittedFields._.EmitCond
d_EmitCond_154 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Image.EmittedFields._.LdC
d_LdC_156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  ()
d_LdC_156 = erased
-- Once.LinCore.VCode.Image.EmittedFields._.OpndOk
d_OpndOk_160 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 -> ()
d_OpndOk_160 = erased
-- Once.LinCore.VCode.Image.EmittedFields._.PForm
d_PForm_162 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Image.EmittedFields._.Plain
d_Plain_164 a0 a1 a2 = ()
-- Once.LinCore.VCode.Image.EmittedFields._.SForm
d_SForm_166 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Image.EmittedFields._.Forms.tailOf
d_tailOf_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_tailOf_332 v0 ~v1 = du_tailOf_332 v0
du_tailOf_332 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_tailOf_332 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
      (coe v0) v1 v3 v4 v5 v6 v7 v8
-- Once.LinCore.VCode.Image.EmittedFields._.fetch
d_fetch_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
d_fetch_518 ~v0 ~v1 = du_fetch_518
du_fetch_518 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
du_fetch_518 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.LinCore.VCode.Image.EmittedFields._.find-entry
d_find'45'entry_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe Integer
d_find'45'entry_522 ~v0 v1 = du_find'45'entry_522 v1
du_find'45'entry_522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe Integer
du_find'45'entry_522 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'entry_288 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.find-fn
d_find'45'fn_524 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Maybe Integer
d_find'45'fn_524 ~v0 v1 = du_find'45'fn_524 v1
du_find'45'fn_524 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Maybe Integer
du_find'45'fn_524 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'fn_300 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields._.find-thunk
d_find'45'thunk_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'thunk_526 ~v0 v1 = du_find'45'thunk_526 v1
du_find'45'thunk_526 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
du_find'45'thunk_526 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'thunk_294 (coe v0)
-- Once.LinCore.VCode.Image.EmittedFields.NoRecI
d_NoRecI_528 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_NoRecI_528 = erased
-- Once.LinCore.VCode.Image.EmittedFields.VS
d_VS_530 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_VS_530 = erased
-- Once.LinCore.VCode.Image.EmittedFields.SzI
d_SzI_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()
d_SzI_534 = erased
-- Once.LinCore.VCode.Image.EmittedFields.TgI
d_TgI_566 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()
d_TgI_566 = erased
-- Once.LinCore.VCode.Image.EmittedFields.CodeP
d_CodeP_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()
d_CodeP_572 = erased
-- Once.LinCore.VCode.Image.EmittedFields.CallR
d_CallR_584 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_CallR_584 = erased
-- Once.LinCore.VCode.Image.EmittedFields.CodeR
d_CodeR_594 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 -> ()
d_CodeR_594 = erased
-- Once.LinCore.VCode.Image.EmittedFields.∧-l
d_'8743''45'l_608 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_608 = erased
-- Once.LinCore.VCode.Image.EmittedFields.∧-r
d_'8743''45'r_616 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_616 = erased
-- Once.LinCore.VCode.Image.EmittedFields.allB
d_allB_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> Bool) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_allB_626 ~v0 ~v1 ~v2 v3 ~v4 = du_allB_626 v3
du_allB_626 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_allB_626 v0
  = case coe v0 of
      [] -> coe MAlonzo.Code.Data.List.Relation.Unary.All.C_'91''93'_50
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 erased
             (coe du_allB_626 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.just-of
d_just'45'of_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny -> Bool) ->
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_just'45'of_648 ~v0 ~v1 ~v2 ~v3 v4 ~v5 = du_just'45'of_648 v4
du_just'45'of_648 ::
  Maybe AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_just'45'of_648 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.callsAll
d_callsAll_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_callsAll_664 ~v0 ~v1 ~v2 v3 ~v4 = du_callsAll_664 v3
du_callsAll_664 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny
du_callsAll_664 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
             (coe du_callsAll_664 (coe v2))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v1 v2 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v1
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
        -> coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.callsAllF
d_callsAllF_712 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_callsAllF_712 ~v0 ~v1 ~v2 v3 ~v4 = du_callsAllF_712 v3
du_callsAllF_712 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_callsAllF_712 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_callsAll_664
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (coe
            (\ v1 v2 ->
               coe
                 du_callsAll_664
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v1))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))
         (coe
            du_allB_626
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))))
-- Once.LinCore.VCode.Image.EmittedFields.Made
d_Made_728 a0 a1 a2 a3 = ()
data T_Made_728 = C_made_746 AgdaAny AgdaAny AgdaAny
-- Once.LinCore.VCode.Image.EmittedFields.Made.size
d_size_740 :: T_Made_728 -> AgdaAny
d_size_740 v0
  = case coe v0 of
      C_made_746 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Made.tag
d_tag_742 :: T_Made_728 -> AgdaAny
d_tag_742 v0
  = case coe v0 of
      C_made_746 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Made.code
d_code_744 :: T_Made_728 -> AgdaAny
d_code_744 v0
  = case coe v0 of
      C_made_746 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Known
d_Known_752 a0 a1 a2 a3 = ()
newtype T_Known_752 = C_known_766 T_Made_728
-- Once.LinCore.VCode.Image.EmittedFields.Known.is
d_is_762 :: T_Known_752 -> T_Made_728
d_is_762 v0
  = case coe v0 of
      C_known_766 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Known.call
d_call_764 ::
  T_Known_752 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_call_764 = erased
-- Once.LinCore.VCode.Image.EmittedFields.knownF
d_knownF_772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_knownF_772 ~v0 ~v1 ~v2 v3 v4 ~v5 = du_knownF_772 v3 v4
du_knownF_772 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_knownF_772 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_allF'45'map_516
      (coe
         (\ v2 v3 ->
            coe
              C_known_766 (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v3))))
      (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_allF'45'zip_590
         (coe v0) (coe v1) (coe du_callsAllF_712 (coe v0)))
-- Once.LinCore.VCode.Image.EmittedFields.Shape
d_Shape_798 a0 a1 a2 a3 a4 a5 = ()
data T_Shape_798
  = C_shp_824 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 AgdaAny AgdaAny
              AgdaAny
-- Once.LinCore.VCode.Image.EmittedFields.Shape.vs
d_vs_816 :: T_Shape_798 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_vs_816 v0
  = case coe v0 of
      C_shp_824 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Shape.zf
d_zf_818 :: T_Shape_798 -> AgdaAny
d_zf_818 v0
  = case coe v0 of
      C_shp_824 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Shape.to
d_to_820 :: T_Shape_798 -> AgdaAny
d_to_820 v0
  = case coe v0 of
      C_shp_824 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Shape.fit
d_fit_822 :: T_Shape_798 -> AgdaAny
d_fit_822 v0
  = case coe v0 of
      C_shp_824 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Meant
d_Meant_830 a0 a1 a2 a3 = ()
data T_Meant_830
  = C_mnt_852 AgdaAny AgdaAny
              (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
               MAlonzo.Code.Once.CCC.Machine.FnCall.T_FnCall_8 ->
               MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14)
              AgdaAny
-- Once.LinCore.VCode.Image.EmittedFields.Meant.min
d_min_844 :: T_Meant_830 -> AgdaAny
d_min_844 v0
  = case coe v0 of
      C_mnt_852 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Meant.tag
d_tag_846 :: T_Meant_830 -> AgdaAny
d_tag_846 v0
  = case coe v0 of
      C_mnt_852 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Meant.call
d_call_848 ::
  T_Meant_830 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.CCC.Machine.FnCall.T_FnCall_8 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_call_848 v0
  = case coe v0 of
      C_mnt_852 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.Meant.code
d_code_850 :: T_Meant_830 -> AgdaAny
d_code_850 v0
  = case coe v0 of
      C_mnt_852 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.triv
d_triv_862 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> T_Shape_798
d_triv_862 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_triv_862 v6 v7 v8 v9 v10
du_triv_862 ::
  AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> AgdaAny -> T_Shape_798
du_triv_862 v0 v1 v2 v3 v4
  = coe
      C_shp_824
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1))
      (coe v2) (coe v3) (coe v4)
-- Once.LinCore.VCode.Image.EmittedFields.plain-shape
d_plain'45'shape_882 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_Plain_688 ->
  T_Shape_798
d_plain'45'shape_882 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6
  = du_plain'45'shape_882 v6
du_plain'45'shape_882 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_Plain_688 ->
  T_Shape_798
du_plain'45'shape_882 v0
  = coe
      seq (coe v0)
      (coe
         du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
-- Once.LinCore.VCode.Image.EmittedFields.plain-meant
d_plain'45'meant_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_Plain_688 ->
  T_Meant_830
d_plain'45'meant_888 ~v0 ~v1 ~v2 ~v3 v4 = du_plain'45'meant_888 v4
du_plain'45'meant_888 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_Plain_688 ->
  T_Meant_830
du_plain'45'meant_888 v0
  = coe
      seq (coe v0)
      (coe
         C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
         (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
-- Once.LinCore.VCode.Image.EmittedFields.Opnds
d_Opnds_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool -> Bool -> ()
d_Opnds_910 = erased
-- Once.LinCore.VCode.Image.EmittedFields.fit-true
d_fit'45'true_924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fit'45'true_924 = erased
-- Once.LinCore.VCode.Image.EmittedFields.fit-reg
d_fit'45'reg_936 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fit'45'reg_936 = erased
-- Once.LinCore.VCode.Image.EmittedFields.fit-lit
d_fit'45'lit_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fit'45'lit_952 = erased
-- Once.LinCore.VCode.Image.EmittedFields.fit-of
d_fit'45'of_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fit'45'of_966 = erased
-- Once.LinCore.VCode.Image.EmittedFields.br-shape
d_br'45'shape_1014 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Cond_886 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_EmitCond_666 ->
  Bool -> MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> T_Shape_798
d_br'45'shape_1014 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10
  = du_br'45'shape_1014 v8
du_br'45'shape_1014 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_EmitCond_666 ->
  T_Shape_798
du_br'45'shape_1014 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_ec'45'tag_672
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_ec'45'cmp_680 v4
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_ec'45'mem_686
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.straight-shape
d_straight'45'shape_1048 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Bool ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_SForm_826 ->
  T_Shape_798
d_straight'45'shape_1048 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_straight'45'shape_1048 v7
du_straight'45'shape_1048 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_SForm_826 ->
  T_Shape_798
du_straight'45'shape_1048 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'plain_834 v2
        -> coe du_plain'45'shape_882 (coe v2)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'tag_842 v1 v3
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'code_850 v1 v3
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'alloc_858 v1 v3
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'free_868 v1 v3
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'chain_880 v1 v2 v4
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'sig_888 v1 v2 v3 v4
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'fn_896 v2 v3 v4
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'top_904 v2 v3 v4
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'clos_914 v1 v2 v3 v4 v5
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'stack_920 v1 v3 v4
        -> coe
             seq (coe v4)
             (coe
                du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'list_926 v1 v3 v4
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.shape
d_shape_1064 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  Bool ->
  Bool ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_PForm_972 ->
  T_Shape_798
d_shape_1064 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 = du_shape_1064 v8
du_shape_1064 ::
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_PForm_972 ->
  T_Shape_798
du_shape_1064 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'b_982 v2
        -> case coe v2 of
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45's_944 v4
               -> coe du_straight'45'shape_1048 (coe v4)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'jmp_948
               -> coe
                    du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'br_956 v4
               -> coe du_br'45'shape_1014 (coe v4)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'ret_960
               -> coe
                    du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'lv_962
               -> coe
                    du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'lab_966 v4
               -> coe
                    du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'ent_988
        -> coe
             du_triv_862 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.E._.tailOf
d_tailOf_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_tailOf_1108 v0 ~v1 v2 ~v3 v4 v5 v6 v7
  = du_tailOf_1108 v0 v2 v4 v5 v6 v7
du_tailOf_1108 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_tailOf_1108 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Image.EmittedFields.E._.frOf
d_frOf_1112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frOf_1112 v0 ~v1 v2 ~v3 v4 v5 v6 v7
  = du_frOf_1112 v0 v2 v4 v5 v6 v7
du_frOf_1112 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_frOf_1112 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_frOf_3172 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Image.EmittedFields.E._.progC
d_progC_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_progC_1114 v0 ~v1 v2 ~v3 v4 v5 v6 v7
  = du_progC_1114 v0 v2 v4 v5 v6 v7
du_progC_1114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_progC_1114 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_3186 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
-- Once.LinCore.VCode.Image.EmittedFields.E.shapes
d_shapes_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_shapes_1124 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 v11 v12
  = du_shapes_1124 v0 v1 v2 v3 v4 v5 v6 v7 v11 v12
du_shapes_1124 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_shapes_1124 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
      (coe (\ v10 -> coe du_shape_1064))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
         (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
         (coe v9))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_progF_2998
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
         (coe v7) (coe v8) (coe v9)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_anyF_620
            v8)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_anyFs_626
            (coe v9)))
-- Once.LinCore.VCode.Image.EmittedFields.E.shapes′
d_shapes'8242'_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_shapes'8242'_1136 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      du_shapes_1124 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6) (coe v7)
-- Once.LinCore.VCode.Image.EmittedFields.E.tailS
d_tailS_1146 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_tailS_1146 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
      (coe (\ v10 v11 -> d_vs_816 (coe v11)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
         (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
         (coe v9))
      (coe d_shapes'8242'_1136 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9)
-- Once.LinCore.VCode.Image.EmittedFields.E.em-zero
d_em'45'zero_1156 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_em'45'zero_1156 = erased
-- Once.LinCore.VCode.Image.EmittedFields.E.em-start
d_em'45'start_1172 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_em'45'start_1172 = erased
-- Once.LinCore.VCode.Image.EmittedFields.E.em-image
d_em'45'image_1200 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_em'45'image_1200 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (coe
            (\ v10 v11 ->
               MAlonzo.Code.Once.CCC.Machine.FrameFree.d_emittable'45'image_34
                 (coe v10)
                 (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v11))))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
            (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
            (coe v9))
         (coe
            d_tailS_1146 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9)))
-- Once.LinCore.VCode.Image.EmittedFields.E.no-lrec
d_no'45'lrec_1220 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'lrec_1220 = erased
-- Once.LinCore.VCode.Image.EmittedFields.E.no-srec
d_no'45'srec_1252 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_no'45'srec_1252 = erased
-- Once.LinCore.VCode.Image.EmittedFields.E.no-zf
d_no'45'zf_1278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_no'45'zf_1278 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 erased
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164 erased
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
            (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
            (coe v9))
         (coe d_shapes'8242'_1136 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9))
-- Once.LinCore.VCode.Image.EmittedFields.E.em-zf
d_em'45'zf_1284 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_em'45'zf_1284 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.CCC.Machine.Z90ZeroFlag.du_guard'45'none_204
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_3186 (coe v0)
         (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8) (coe v9))
      (coe
         d_no'45'zf_1278 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
         (coe v5) (coe v6) (coe v7) (coe v8) (coe v9))
-- Once.LinCore.VCode.Image.EmittedFields.E._.none
d_none_1300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_none_1300 = erased
-- Once.LinCore.VCode.Image.EmittedFields.E.em-to
d_em'45'to_1314 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_em'45'to_1314 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (coe (\ v10 v11 -> d_to_820 (coe v11)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
            (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
            (coe v9))
         (coe d_shapes'8242'_1136 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9))
-- Once.LinCore.VCode.Image.EmittedFields.E.em-fit
d_em'45'fit_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_em'45'fit_1328 v0 v1 v2 v3 v4 v5 v6 v7 ~v8 ~v9 ~v10 v11 v12
  = du_em'45'fit_1328 v0 v1 v2 v3 v4 v5 v6 v7 v11 v12
du_em'45'fit_1328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_em'45'fit_1328 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (coe (\ v10 v11 -> d_fit_822 (coe v11)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
            (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
            (coe v9))
         (coe
            du_shapes_1124 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
            (coe v5) (coe v6) (coe v7) (coe v8) (coe v9)))
-- Once.LinCore.VCode.Image.EmittedFields.E.EN.bodyNE
d_bodyNE_1338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_bodyNE_1338 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts.du_bodyNE_904
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7)
-- Once.LinCore.VCode.Image.EmittedFields.E.EN.entry-go
d_entry'45'go_1340 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entry'45'go_1340 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                   v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts.du_entry'45'go_926
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7)
      (coe
         (\ v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v15)))
      v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Image.EmittedFields.E.EN.entry-in
d_entry'45'in_1342 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entry'45'in_1342 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                   v14
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts.du_entry'45'in_1024
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7)
      (coe
         (\ v15 ->
            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v15)))
      v9 v10 v11 v12
-- Once.LinCore.VCode.Image.EmittedFields.E.EN.entryAt
d_entryAt_1344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_entryAt_1344 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts.du_entryAt_980
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7)
      (coe
         (\ v13 ->
            MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v13)))
      v8 v9 v10 v11
-- Once.LinCore.VCode.Image.EmittedFields.E.EN.restNE
d_restNE_1346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_restNE_1346 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts.du_restNE_910
      (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
      (coe v7)
-- Once.LinCore.VCode.Image.EmittedFields.E.found
d_found_1358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_found_1358 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 ~v12
  = du_found_1358 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
du_found_1358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_found_1358 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts.du_entryAt_980
            (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
            (coe v7)
            (coe
               (\ v12 ->
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v12)))
            (coe v8) (coe v9) (coe v10) (coe v11)))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Emit.ImageFacts.du_entryAt_980
               (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
               (coe v7)
               (coe
                  (\ v12 ->
                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v12)))
               (coe v8) (coe v9) (coe v10) (coe v11))))
-- Once.LinCore.VCode.Image.EmittedFields.E._.img
d_img_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_img_1380 v0 ~v1 v2 ~v3 v4 v5 v6 v7 v8 v9
  = du_img_1380 v0 v2 v4 v5 v6 v7 v8 v9
du_img_1380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_img_1380 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.d_progC_3186 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6) (coe v7)
-- Once.LinCore.VCode.Image.EmittedFields.E._.callee
d_callee_1390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  [Integer] ->
  [Integer] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_callee_1390 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 ~v12 ~v13
  = du_callee_1390 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
du_callee_1390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_callee_1390 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = coe
      du_found_1358 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe v6) (coe v7) (coe v8) (coe v9)
      (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_just'45'of_648
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Check.Soundness.du_lookupF_1266
               (coe v9)
               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))))
-- Once.LinCore.VCode.Image.EmittedFields.E._.meant-s
d_meant'45's_1402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_SForm_826 ->
  T_Meant_830
d_meant'45's_1402 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'plain_834 v13
        -> coe du_plain'45'meant_888 (coe v13)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'tag_842 v12 v14
        -> coe
             C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe d_tag_742 (coe d_is_762 (coe v14))) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'code_850 v12 v14
        -> case coe v10 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v16 v17
               -> case coe v16 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3758 v18
                      -> coe
                           C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                           (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                           (coe
                              du_found_1358 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                              (coe v6) (coe v7) (coe v8) (coe v9)
                              (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v18))
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                 (coe d_code_744 (coe d_is_762 (coe v14)))))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'alloc_858 v12 v14
        -> coe
             C_mnt_852 (coe d_size_740 (coe d_is_762 (coe v14)))
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'free_868 v12 v14
        -> coe
             C_mnt_852 (coe d_size_740 (coe d_is_762 (coe v14)))
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'chain_880 v12 v13 v15
        -> coe
             C_mnt_852 (coe d_size_740 (coe d_is_762 (coe v15)))
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'sig_888 v12 v13 v14 v15
        -> coe
             C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'fn_896 v13 v14 v15
        -> coe
             C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe
                (\ v16 v17 ->
                   seq
                     (coe v17)
                     (coe
                        du_callee_1390 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v16))))
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'top_904 v13 v14 v15
        -> coe
             C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe
                (\ v16 v17 ->
                   seq
                     (coe v17)
                     (coe
                        du_callee_1390 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                        (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v16))))
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'clos_914 v12 v13 v14 v15 v16
        -> coe
             C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'stack_920 v12 v14 v15
        -> coe
             seq (coe v15)
             (coe
                C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8))
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'list_926 v12 v14 v15
        -> case coe v15 of
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_lo'45'take_790
               -> coe
                    C_mnt_852 (coe d_size_740 (coe d_is_762 (coe v14)))
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_lo'45'give_798
               -> coe
                    C_mnt_852 (coe d_size_740 (coe d_is_762 (coe v14)))
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_lo'45'bump_806
               -> coe
                    C_mnt_852 (coe d_size_740 (coe d_is_762 (coe v14)))
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_lo'45'bumpt_814
               -> coe
                    C_mnt_852 (coe d_size_740 (coe d_is_762 (coe v14)))
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_lo'45'fits_816
               -> coe
                    C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_lo'45'room_820
               -> coe
                    C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.E._.meant
d_meant_1486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.T_PForm_972 ->
  T_Meant_830
d_meant_1486 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = case coe v11 of
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'b_982 v13
        -> case coe v13 of
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45's_944 v15
               -> coe
                    d_meant'45's_1402 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                    (coe v5) (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v15)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'jmp_948
               -> coe
                    C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'br_956 v15
               -> coe
                    C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'ret_960
               -> coe
                    C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'lv_962
               -> coe
                    C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'lab_966 v15
               -> coe
                    C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
                    (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.C_x'45'ent_988
        -> coe
             C_mnt_852 (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) erased
             (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Image.EmittedFields.E._.Facts.meants
d_meants_1508 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_meants_1508 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
      (coe
         d_meant_1486 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe v6) (coe v7) (coe v8) (coe v9))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
         (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
         (coe v9))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_progF_2998
         (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
         (coe v7) (coe v8) (coe v9) (coe v10) (coe v11))
-- Once.LinCore.VCode.Image.EmittedFields.E._.Facts.em-alloc
d_em'45'alloc_1510 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_em'45'alloc_1510 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (coe (\ v12 v13 -> d_min_844 (coe v13)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
            (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
            (coe v9))
         (coe
            d_meants_1508 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)))
-- Once.LinCore.VCode.Image.EmittedFields.E._.Facts.em-tags
d_em'45'tags_1512 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_em'45'tags_1512 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
      (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
      (coe
         MAlonzo.Code.Data.List.Relation.Unary.All.du_map_164
         (coe (\ v12 v13 -> d_tag_846 (coe v13)))
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
            (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
            (coe v9))
         (coe
            d_meants_1508 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
            (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)))
-- Once.LinCore.VCode.Image.EmittedFields.E._.Facts.em-calls
d_em'45'calls_1522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.FnCall.T_FnCall_8 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_em'45'calls_1522 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13
                   v14 ~v15 v16
  = du_em'45'calls_1522
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v14 v16
du_em'45'calls_1522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  MAlonzo.Code.Once.CCC.Machine.FnCall.T_FnCall_8 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_em'45'calls_1522 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14
  = let v15 = subInt (coe v12) (coe (1 :: Integer)) in
    coe
      (coe
         d_call_848
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch'45'All_5698
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
               (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
               (coe v9))
            (coe v15)
            (coe
               d_meants_1508 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11)))
         v13 v14)
-- Once.LinCore.VCode.Image.EmittedFields.E._.Facts.em-code
d_em'45'code_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_em'45'code_1544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 ~v13
                  ~v14 ~v15
  = du_em'45'code_1544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
du_em'45'code_1544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_930 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 -> Integer) ->
  (MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Bool) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_em'45'code_1544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = let v13 = subInt (coe v12) (coe (1 :: Integer)) in
    coe
      (coe
         d_code_850
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch'45'All_5698
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Image.EveryInstruction.du_tailOf_1302
               (coe v0) (coe v2) (coe v4) (coe v5) (coe v6) (coe v7) (coe v8)
               (coe v9))
            (coe v13)
            (coe
               d_meants_1508 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
               (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11))))
