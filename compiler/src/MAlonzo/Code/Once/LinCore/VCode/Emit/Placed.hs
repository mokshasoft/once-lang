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

module MAlonzo.Code.Once.LinCore.VCode.Emit.Placed where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.Base
import qualified MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Emit
import qualified MAlonzo.Code.Once.LinCore.VCode.Machine.Straight
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Emit.Placed._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Emit.Placed._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Emit.Placed._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Emit.Placed._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp
d_Susp_44 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState
d_VState_50 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Emit.Placed._.Machine.blockAt
d_blockAt_54 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_blockAt_54 ~v0 = du_blockAt_54
du_blockAt_54 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_blockAt_54 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1032 v5 v6
-- Once.LinCore.VCode.Emit.Placed._.Machine.callS
d_callS_56 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_callS_56 ~v0 = du_callS_56
du_callS_56 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_callS_56 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_callS_1122 v0 v2 v4 v5 v6
      v7 v8 v9
-- Once.LinCore.VCode.Emit.Placed._.Machine.jumpS
d_jumpS_66 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_jumpS_66 ~v0 = du_jumpS_66
du_jumpS_66 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_jumpS_66 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_jumpS_1142 v2 v5 v6 v7
-- Once.LinCore.VCode.Emit.Placed._.Machine.retS
d_retS_70 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_retS_70 ~v0 = du_retS_70
du_retS_70 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_retS_70 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_retS_1154 v2 v5 v6 v7
-- Once.LinCore.VCode.Emit.Placed._.Machine.stepS
d_stepS_72 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_stepS_72 ~v0 = du_stepS_72
du_stepS_72 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_stepS_72 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepS_1202 v0 v2 v3 v4 v5
      v6
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.sblocks
d_sblocks_84 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_sblocks_84 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sblocks_1060 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.scode
d_scode_86 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_scode_86 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_scode_1064 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.senv
d_senv_88 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_88 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_senv_1062 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.sframe
d_sframe_90 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 -> Integer
d_sframe_90 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sframe_1058 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.sres
d_sres_92 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 -> [AgdaAny]
d_sres_92 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sres_1066 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.blocks
d_blocks_96 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_96 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.code
d_code_98 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_98 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1088 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.env
d_env_100 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_100 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.frame
d_frame_102 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> Integer
d_frame_102 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.stack
d_stack_104 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046]
d_stack_104 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.vmem
d_vmem_106 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_vmem_106 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VBlock.body
d_body_206 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_body_206 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VBlock.params
d_params_208 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 -> [AgdaAny]
d_params_208 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.blocks
d_blocks_224 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_224 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.entry
d_entry_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.frame
d_frame_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_246 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.name
d_name_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_244 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.params
d_params_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.retw
d_retw_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_254 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Headed
d_Headed_292 a0 a1 a2 = ()
-- Once.LinCore.VCode.Emit.Placed.Suffix
d_Suffix_324 a0 a1 a2 a3 = ()
data T_Suffix_324
  = C_here_330 |
    C_there_338 MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
                T_Suffix_324
-- Once.LinCore.VCode.Emit.Placed.BlockIn
d_BlockIn_344 a0 a1 a2 a3 = ()
data T_BlockIn_344 = C_bhere_352 | C_bthere_358 T_BlockIn_344
-- Once.LinCore.VCode.Emit.Placed.Pos
d_Pos_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_Pos_362 = erased
-- Once.LinCore.VCode.Emit.Placed.PlacedIn
d_PlacedIn_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_PlacedIn_372 = erased
-- Once.LinCore.VCode.Emit.Placed.pos-tail
d_pos'45'tail_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_pos'45'tail_388 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_pos'45'tail_388 v3 v5
du_pos'45'tail_388 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_pos'45'tail_388 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_there_338 v0 v2)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
                      -> coe
                           MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                                 (coe C_there_338 v0 v6)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.prevS
d_prevS_404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_324 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_prevS_404 ~v0 ~v1 ~v2 ~v3 v4 = du_prevS_404 v4
du_prevS_404 ::
  T_Suffix_324 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_prevS_404 v0
  = case coe v0 of
      C_here_330 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_there_338 v1 v4
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.prevP
d_prevP_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_prevP_416 ~v0 ~v1 ~v2 ~v3 v4 = du_prevP_416 v4
du_prevP_416 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_prevP_416 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> coe du_prevS_404 (coe v1)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                      -> coe du_prevS_404 (coe v5)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp
d_Susp_440 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState
d_VState_444 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Emit.Placed.Placed._.blockAt
d_blockAt_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_blockAt_448 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_blockAt_448
du_blockAt_448 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_blockAt_448
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1032
-- Once.LinCore.VCode.Emit.Placed.Placed._.callS
d_callS_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_callS_450 ~v0 v1 ~v2 v3 ~v4 v5 ~v6 = du_callS_450 v1 v3 v5
du_callS_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_callS_450 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_callS_1122 (coe v0)
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Emit.Placed.Placed._.jumpS
d_jumpS_458 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_jumpS_458 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_jumpS_458 v3
du_jumpS_458 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_jumpS_458 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_jumpS_1142 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.retS
d_retS_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_retS_460 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_retS_460 v3
du_retS_460 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_retS_460 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_retS_1154 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.stepS
d_stepS_462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
d_stepS_462 ~v0 v1 ~v2 v3 v4 v5 ~v6 = du_stepS_462 v1 v3 v4 v5
du_stepS_462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070
du_stepS_462 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepS_1202 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.sblocks
d_sblocks_470 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_sblocks_470 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sblocks_1060 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.scode
d_scode_472 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_scode_472 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_scode_1064 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.senv
d_senv_474 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_474 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_senv_1062 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.sframe
d_sframe_476 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 -> Integer
d_sframe_476 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sframe_1058 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.sres
d_sres_478 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 -> [AgdaAny]
d_sres_478 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sres_1066 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.blocks
d_blocks_482 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_482 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1086 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.code
d_code_484 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_484 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1088 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.env
d_env_486 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_486 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1090 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.frame
d_frame_488 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> Integer
d_frame_488 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1084 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.stack
d_stack_490 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046]
d_stack_490 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1094 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.vmem
d_vmem_492 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_vmem_492 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1092 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed.SPlaced
d_SPlaced_516 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046 -> ()
d_SPlaced_516 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed
d_Placed_524 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_Placed_524
  = C_placed_540 MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
                 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                 MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed.F
d_F_534 ::
  T_Placed_524 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_F_534 v0
  = case coe v0 of
      C_placed_540 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed.at
d_at_536 :: T_Placed_524 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_536 v0
  = case coe v0 of
      C_placed_540 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed.stk
d_stk_538 ::
  T_Placed_524 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_stk_538 v0
  = case coe v0 of
      C_placed_540 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.ifP
d_ifP_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> ()) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_ifP_550 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12
  = du_ifP_550 v8 v11 v12
du_ifP_550 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_ifP_550 v0 v1 v2 = if coe v0 then coe v1 else coe v2
-- Once.LinCore.VCode.Emit.Placed.Placed.maybeP
d_maybeP_576 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  () ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> ()) ->
  (AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Maybe AgdaAny ->
  (AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
d_maybeP_576 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
             v13
  = du_maybeP_576 v11 v12 v13
du_maybeP_576 ::
  Maybe AgdaAny ->
  (AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
du_maybeP_576 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v1 v3 erased
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.blockAt-in
d_blockAt'45'in_598 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_BlockIn_344
d_blockAt'45'in_598 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10
  = du_blockAt'45'in_598 v7 v8
du_blockAt'45'in_598 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> T_BlockIn_344
du_blockAt'45'in_598 v0 v1
  = case coe v0 of
      (:) v2 v3
        -> case coe v1 of
             0 -> coe C_bhere_352
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe C_bthere_358 (coe du_blockAt'45'in_598 (coe v3) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.same
d_same_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  T_Placed_524 -> T_Placed_524
d_same_632 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 v16
  = du_same_632 v16
du_same_632 :: T_Placed_524 -> T_Placed_524
du_same_632 v0 = coe v0
-- Once.LinCore.VCode.Emit.Placed.Placed.next
d_next_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  T_Placed_524 -> T_Placed_524
d_next_660 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 v17
  = du_next_660 v10 v17
du_next_660 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  T_Placed_524 -> T_Placed_524
du_next_660 v0 v1
  = case coe v1 of
      C_placed_540 v2 v3 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    C_placed_540 (coe v2)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                       (coe du_pos'45'tail_388 (coe v0) (coe v6)))
                    (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.jumpP
d_jumpP_676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer -> [AgdaAny] -> T_Placed_524 -> T_Placed_524
d_jumpP_676 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_jumpP_676 v7 v8 v9 v10
du_jumpP_676 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer -> [AgdaAny] -> T_Placed_524 -> T_Placed_524
du_jumpP_676 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v4 v5 v6 v7 v8 v9
        -> case coe v3 of
             C_placed_540 v10 v11 v12
               -> case coe v11 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                      -> coe
                           du_maybeP_576
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1032 (coe v5)
                              (coe v1))
                           (coe
                              (\ v15 v16 ->
                                 coe
                                   du_maybeP_576
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v7)
                                      (coe v2))
                                   (coe
                                      (\ v17 v18 ->
                                         coe
                                           C_placed_540 (coe v10)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v13)
                                              (coe
                                                 MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                 (coe
                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                    (coe v15)
                                                    (coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe du_blockAt'45'in_598 (coe v5) (coe v1))
                                                       (coe C_here_330)))))
                                           (coe v12)))
                                   (coe v3)))
                           (coe v3)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.callP
d_callP_730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  [AgdaAny] -> T_Placed_524 -> T_Placed_524
d_callP_730 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
            ~v13 v14 ~v15 ~v16 v17
  = du_callP_730 v9 v14 v17
du_callP_730 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Placed_524 -> T_Placed_524
du_callP_730 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             C_placed_540 v4 v5 v6
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                      -> coe
                           C_placed_540 (coe v3)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                              (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_here_330)))
                           (coe
                              MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                    (coe du_pos'45'tail_388 (coe v0) (coe v8))))
                              v6)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.retP
d_retP_766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  T_Placed_524 -> T_Placed_524
d_retP_766 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
           v13 v14 v15
  = du_retP_766 v12 v13 v14 v15
du_retP_766 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  T_Placed_524 -> T_Placed_524
du_retP_766 v0 v1 v2 v3
  = case coe v0 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             seq (coe v4)
             (case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
                  -> case coe v2 of
                       MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v9 v10
                         -> case coe v9 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                                -> coe C_placed_540 (coe v11) (coe v12) (coe v10)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.step
d_step_814 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  T_Placed_524 -> T_Placed_524
d_step_814 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8
  = du_step_814 v1 v6 v7 v8
du_step_814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  T_Placed_524 -> T_Placed_524
du_step_814 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v4 v5 v6 v7 v8 v9
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v10 v11
               -> coe
                    du_stepH_838 (coe v0) (coe v1) (coe v7) (coe v8) (coe v10)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_520
                       (coe v10))
                    (coe v3)
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v10 v11
               -> coe
                    du_ifP_550
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v8)))
                    (coe v3) (coe du_jumpP_676 (coe v2) (coe v10) (coe v11) (coe v3))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v10 v11 v12 v13 v14
               -> coe
                    du_ifP_550
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v8)))
                    (coe v3)
                    (coe
                       du_maybeP_576 (coe v7 v10)
                       (coe
                          (\ v15 v16 ->
                             coe
                               du_maybeP_576
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                  (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v15)))
                               (coe
                                  (\ v17 v18 ->
                                     coe
                                       du_ifP_550 (coe v17)
                                       (coe du_jumpP_676 (coe v2) (coe v11) (coe v12) (coe v3))
                                       (coe du_jumpP_676 (coe v2) (coe v13) (coe v14) (coe v3))))
                               (coe v3)))
                       (coe v3))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v10
               -> coe
                    du_ifP_550
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v8)))
                    (coe v3)
                    (coe
                       du_retP_766 (coe v9)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v7)
                          (coe v10))
                       (coe d_stk_538 (coe v3)) (coe v3))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
               -> coe
                    du_ifP_550
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v8)))
                    (coe v3) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.stepH
d_stepH_838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  T_Placed_524 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  T_Placed_524 -> T_Placed_524
d_stepH_838 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 v11 v12 ~v13
            ~v14 v15 v16 v17
  = du_stepH_838 v1 v6 v11 v12 v15 v16 v17
du_stepH_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  T_Placed_524 -> T_Placed_524
du_stepH_838 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'call_492
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v10 v11 v12
               -> coe
                    du_ifP_550
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v3)))
                    (coe v6)
                    (coe
                       du_maybeP_576
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v2)
                          (coe v11))
                       (coe
                          (\ v13 v14 ->
                             coe
                               du_callP_730 (coe v4)
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1022 (coe v1)
                                  (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                               (coe v6)))
                       (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'callt_500
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v10 v11 v12
               -> coe
                    du_ifP_550
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v3)))
                    (coe v6)
                    (coe
                       du_maybeP_576
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v2)
                          (coe v11))
                       (coe
                          (\ v13 v14 ->
                             coe
                               du_callP_730 (coe v4)
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1022 (coe v1)
                                  (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                               (coe v6)))
                       (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'callc_510
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v11 v12 v13 v14
               -> coe
                    du_ifP_550
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v3)))
                    (coe v6)
                    (coe
                       du_maybeP_576 (coe v2 v11)
                       (coe
                          (\ v15 v16 ->
                             coe
                               du_maybeP_576
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v2)
                                  (coe v13))
                               (coe
                                  (\ v17 v18 ->
                                     coe
                                       du_maybeP_576
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_codeEntry_1190
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_358
                                             (coe v0)
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3702
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3684
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3676
                                                      (coe
                                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                      (coe v12)))
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Syntax.du_withI_368
                                                (coe v15) (coe v3))))
                                       (coe
                                          (\ v19 v20 ->
                                             coe
                                               du_callP_730 (coe v4)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1022
                                                  (coe v1) (coe v19))
                                               (coe v6)))
                                       (coe v6)))
                               (coe v6)))
                       (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'straight_514
        -> coe
             du_ifP_550
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v3)))
             (coe v6) (coe du_next_660 (coe v4) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.At
d_At_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> ()
d_At_962 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.Stays
d_Stays_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_Stays_968 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.jumpA
d_jumpA_1034 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jumpA_1034 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_jumpA_1034 v8 v9 v10 v11
du_jumpA_1034 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jumpA_1034 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v4 v5 v6 v7 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_maybeP_576
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1032 (coe v5)
                       (coe v1))
                    (coe
                       (\ v12 v13 ->
                          coe
                            du_maybeP_576
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v7)
                               (coe v2))
                            (coe
                               (\ v14 v15 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                                    (coe
                                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                             (coe du_blockAt'45'in_598 (coe v5) (coe v1))
                                             (coe C_here_330))))))
                            (coe v3)))
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.stay
d_stay_1070 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stay_1070 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_stay_1070 v8 v9
du_stay_1070 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stay_1070 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v2 v3 v4 v5 v6 v7
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
               -> case coe v1 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           (\ v12 ->
                              coe
                                du_go_1098 (coe v6) erased (coe v8)
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_520
                                   (coe v8))
                                (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v8 v9
               -> coe
                    (\ v10 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v6)))
                         (coe v1) (coe du_jumpA_1034 (coe v0) (coe v8) (coe v9) (coe v1)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v8 v9 v10 v11 v12
               -> coe
                    (\ v13 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v6)))
                         (coe v1)
                         (coe
                            du_maybeP_576 (coe v5 v8)
                            (coe
                               (\ v14 v15 ->
                                  coe
                                    du_maybeP_576
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v14)))
                                    (coe
                                       (\ v16 v17 ->
                                          coe
                                            du_ifP_550 (coe v16)
                                            (coe du_jumpA_1034 (coe v0) (coe v9) (coe v10) (coe v1))
                                            (coe
                                               du_jumpA_1034 (coe v0) (coe v11) (coe v12)
                                               (coe v1))))
                                    (coe v1)))
                            (coe v1)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v8
               -> coe (\ v9 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
               -> coe
                    (\ v8 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v6)))
                         (coe v1) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.go
d_go_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1098 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          v13 ~v14 v15 ~v16 v17 v18 v19 ~v20
  = du_go_1098 v13 v15 v17 v18 v19
du_go_1098 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1098 v0 v1 v2 v3 v4
  = coe
      seq (coe v3)
      (coe
         du_ifP_550
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v4))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
            (coe du_pos'45'tail_388 (coe v2) (coe v4))))
-- Once.LinCore.VCode.Emit.Placed.Placed.AtS
d_AtS_1190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> ()
d_AtS_1190 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.jumpAS
d_jumpAS_1206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jumpAS_1206 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_jumpAS_1206 v8 v9 v10 v11
du_jumpAS_1206 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jumpAS_1206 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v4 v5 v6 v7 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_maybeP_576
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1032 (coe v5)
                       (coe v1))
                    (coe
                       (\ v12 v13 ->
                          coe
                            du_maybeP_576
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v7)
                               (coe v2))
                            (coe
                               (\ v14 v15 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v10)
                                       (coe
                                          MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                          (coe
                                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe du_blockAt'45'in_598 (coe v5) (coe v1))
                                                (coe C_here_330)))))
                                    erased))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.stayS
d_stayS_1242 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stayS_1242 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_stayS_1242 v8 v9
du_stayS_1242 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stayS_1242 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v2 v3 v4 v5 v6 v7
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
               -> case coe v1 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           (\ v12 ->
                              coe
                                du_go_1270 (coe v6) erased (coe v8)
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_520
                                   (coe v8))
                                (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v8 v9
               -> coe
                    (\ v10 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v6)))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
                         (coe du_jumpAS_1206 (coe v0) (coe v8) (coe v9) (coe v1)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v8 v9 v10 v11 v12
               -> coe
                    (\ v13 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v6)))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
                         (coe
                            du_maybeP_576 (coe v5 v8)
                            (coe
                               (\ v14 v15 ->
                                  coe
                                    du_maybeP_576
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v14)))
                                    (coe
                                       (\ v16 v17 ->
                                          coe
                                            du_ifP_550 (coe v16)
                                            (coe
                                               du_jumpAS_1206 (coe v0) (coe v9) (coe v10) (coe v1))
                                            (coe
                                               du_jumpAS_1206 (coe v0) (coe v11) (coe v12)
                                               (coe v1))))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                                       erased)))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v8
               -> coe (\ v9 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
               -> coe
                    (\ v8 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v6)))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.go
d_go_1270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1270 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          v13 ~v14 v15 ~v16 v17 v18 v19 ~v20
  = du_go_1270 v13 v15 v17 v18 v19
du_go_1270 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1270 v0 v1 v2 v3 v4
  = coe
      seq (coe v3)
      (coe
         du_ifP_550
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v4))
            erased)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
               (coe du_pos'45'tail_388 (coe v2) (coe v4)))
            erased))
-- Once.LinCore.VCode.Emit.Placed.Placed.AtG
d_AtG_1362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 -> ()
d_AtG_1362 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.Past
d_Past_1374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_Past_1374 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed._.past-tail
d_past'45'tail_1404 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny -> AgdaAny
d_past'45'tail_1404 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                    ~v11 v12 v13
  = du_past'45'tail_1404 v12 v13
du_past'45'tail_1404 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny -> AgdaAny
du_past'45'tail_1404 v0 v1
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2 -> coe v1
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe seq (coe v4) (coe v1)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.jumpAG
d_jumpAG_1428 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jumpAG_1428 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
              v13 v14
  = du_jumpAG_1428 v8 v10 v11 v12 v13 v14
du_jumpAG_1428 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jumpAG_1428 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v6 v7 v8 v9 v10 v11
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
               -> coe
                    du_maybeP_576
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1032 (coe v7)
                       (coe v2))
                    (coe
                       (\ v14 v15 ->
                          coe
                            du_maybeP_576
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_326 (coe v9)
                               (coe v3))
                            (coe
                               (\ v16 v17 ->
                                  coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v12)
                                          (coe
                                             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                             (coe
                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                (coe v14)
                                                (coe
                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                   (coe du_blockAt'45'in_598 (coe v7) (coe v2))
                                                   (coe C_here_330)))))
                                       erased)
                                    (coe
                                       v0
                                       (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                          (coe v14)))))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                               (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) erased)
                               (coe v5))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) erased)
                       (coe v5))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.stayG
d_stayG_1468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stayG_1468 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 ~v12
  = du_stayG_1468 v8 v10 v11
du_stayG_1468 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1070 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stayG_1468 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1096 v3 v4 v5 v6 v7 v8
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v9 v10
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                      -> coe
                           (\ v13 v14 ->
                              coe
                                du_go_1504 v7 erased v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_520
                                   (coe v9))
                                v12 v13 v14)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v9 v10
               -> coe
                    (\ v11 v12 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v7)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased)
                            (coe v11))
                         (coe
                            du_jumpAG_1428 (coe v0) (coe v1) (coe v9) (coe v10) (coe v2)
                            (coe v11)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v9 v10 v11 v12 v13
               -> coe
                    (\ v14 v15 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v7)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased)
                            (coe v14))
                         (coe
                            du_maybeP_576 (coe v6 v9)
                            (coe
                               (\ v16 v17 ->
                                  coe
                                    du_maybeP_576
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v16)))
                                    (coe
                                       (\ v18 v19 ->
                                          coe
                                            du_ifP_550 (coe v18)
                                            (coe
                                               du_jumpAG_1428 (coe v0) (coe v1) (coe v10) (coe v11)
                                               (coe v2) (coe v14))
                                            (coe
                                               du_jumpAG_1428 (coe v0) (coe v1) (coe v12) (coe v13)
                                               (coe v2) (coe v14))))
                                    (coe
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                       (coe
                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                                          erased)
                                       (coe v14))))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                               (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased)
                               (coe v14))))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
               -> coe
                    (\ v9 v10 ->
                       coe
                         du_ifP_550
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v7)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased)
                            (coe v9))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased)
                            (coe v9)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._._.go
d_go_1504 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1046] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1504 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 v15 ~v16 v17 ~v18 ~v19 ~v20 ~v21 v22 v23 v24 ~v25
  = du_go_1504 v15 v17 v22 v23 v24
du_go_1504 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_482 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1504 v0 v1 v2 v3 v4
  = coe
      seq (coe v3)
      (coe
         (\ v5 v6 ->
            coe
              du_ifP_550
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)))
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v4))
                    erased)
                 (coe v5))
              (coe
                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                       (coe du_pos'45'tail_388 (coe v2) (coe v4)))
                    erased)
                 (coe du_past'45'tail_1404 (coe v4) (coe v6)))))
-- Once.LinCore.VCode.Emit.Placed.Sizes._.bufI
d_bufI_1624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
d_bufI_1624 ~v0 ~v1 ~v2 ~v3 = du_bufI_1624
du_bufI_1624 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
du_bufI_1624
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufI_850
-- Once.LinCore.VCode.Emit.Placed.Sizes._.bufOf
d_bufOf_1626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_bufOf_1626 ~v0 ~v1 ~v2 ~v3 = du_bufOf_1626
du_bufOf_1626 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_bufOf_1626
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufOf_2442
-- Once.LinCore.VCode.Emit.Placed.Sizes._.inRegsN
d_inRegsN_1628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer -> Bool
d_inRegsN_1628 ~v0 ~v1 v2 ~v3 = du_inRegsN_1628 v2
du_inRegsN_1628 :: Integer -> Integer -> Bool
du_inRegsN_1628 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_inRegsN_962
      (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Sizes._.retsC
d_retsC_1630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_retsC_1630 ~v0 ~v1 ~v2 ~v3 = du_retsC_1630
du_retsC_1630 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_retsC_1630
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
-- Once.LinCore.VCode.Emit.Placed.Sizes._.retsF
d_retsF_1632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retsF_1632 ~v0 ~v1 ~v2 ~v3 = du_retsF_1632
du_retsF_1632 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_retsF_1632
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsF_992
-- Once.LinCore.VCode.Emit.Placed.Sizes._.sizeBs
d_sizeBs_1634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_1634 ~v0 ~v1 ~v2 ~v3 = du_sizeBs_1634
du_sizeBs_1634 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeBs_1634
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeBs_904
-- Once.LinCore.VCode.Emit.Placed.Sizes._.sizeC
d_sizeC_1636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_1636 ~v0 ~v1 ~v2 ~v3 = du_sizeC_1636
du_sizeC_1636 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_1636
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
-- Once.LinCore.VCode.Emit.Placed.Sizes.buf-suffix
d_buf'45'suffix_1644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_324 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_buf'45'suffix_1644 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_buf'45'suffix_1644 v4 v6
du_buf'45'suffix_1644 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_324 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_buf'45'suffix_1644 v0 v1
  = case coe v1 of
      C_here_330
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                   (coe v0)))
      C_there_338 v2 v5
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe
                MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                (coe
                   MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                (coe
                   MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                   (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufI_850 (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                      (coe v0))))
             (coe
                du_buf'45'suffix_1644
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                   (coe v0))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.buf-head
d_buf'45'head_1656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_buf'45'head_1656 ~v0 ~v1 ~v2 ~v3 v4 v5
  = du_buf'45'head_1656 v4 v5
du_buf'45'head_1656 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_buf'45'head_1656 v0 v1
  = coe
      MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
      (coe
         MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
         (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufI_850 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
            (coe v1)))
-- Once.LinCore.VCode.Emit.Placed.Sizes.bs-acc
d_bs'45'acc_1666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bs'45'acc_1666 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_bs'45'acc_1666 v4 v5
du_bs'45'acc_1666 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_bs'45'acc_1666 v0 v1
  = case coe v0 of
      []
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe
                MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                (coe
                   MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                (coe
                   MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                   (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe
                      MAlonzo.Code.Data.List.Base.du_length_268
                      (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
             (coe
                du_bs'45'acc_1666 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_732
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                         (coe
                            MAlonzo.Code.Data.List.Base.du_foldr_216
                            (let v4 = \ v4 -> addInt (coe (1 :: Integer)) (coe v4) in
                             coe (coe (\ v5 -> v4)))
                            (coe (0 :: Integer))
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.bs-block
d_bs'45'block_1682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_BlockIn_344 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bs'45'block_1682 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bs'45'block_1682 v5 v6 v7
du_bs'45'block_1682 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_BlockIn_344 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_bs'45'block_1682 v0 v1 v2
  = case coe v0 of
      (:) v3 v4
        -> case coe v2 of
             C_bhere_352
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                    (coe
                       MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                       (coe
                          MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                          (coe
                             MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                             (coe
                                MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                          (coe
                             MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                             (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                          (coe
                             MAlonzo.Code.Data.List.Base.du_length_268
                             (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
                       (coe
                          MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
                          (coe
                             MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                             (coe
                                MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                          (coe
                             MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                             (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268
                                (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
                    (coe
                       du_bs'45'acc_1666 (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                             (coe
                                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_732
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                         (coe v3)))))
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                             (coe
                                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                (coe
                                   MAlonzo.Code.Data.List.Base.du_foldr_216
                                   (let v6 = \ v6 -> addInt (coe (1 :: Integer)) (coe v6) in
                                    coe (coe (\ v7 -> v6)))
                                   (coe (0 :: Integer))
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                         (coe v3)))))
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
             C_bthere_358 v7
               -> coe
                    du_bs'45'block_1682 (coe v4)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_732
                                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28 (coe v1)))
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                             (coe
                                MAlonzo.Code.Data.List.Base.du_length_268
                                (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.entry-buf
d_entry'45'buf_1700 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_entry'45'buf_1700 ~v0 ~v1 ~v2 ~v3 v4 = du_entry'45'buf_1700 v4
du_entry'45'buf_1700 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_entry'45'buf_1700 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
         (coe
            MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
            (coe
               MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
         (coe
            MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
            (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
         (coe
            du_bs'45'acc_1666
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_732
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Data.List.Base.du_foldr_216
                     (let v1 = \ v1 -> addInt (coe (1 :: Integer)) (coe v1) in
                      coe (coe (\ v2 -> v1)))
                     (coe (0 :: Integer))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))))
         (coe
            MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
            (coe
               MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
               (coe
                  MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
            (coe
               MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
               (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
            (coe (1 :: Integer))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_916
                  (coe v0)))))
-- Once.LinCore.VCode.Emit.Placed.Sizes.params-buf
d_params'45'buf_1706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_params'45'buf_1706 ~v0 ~v1 ~v2 ~v3 v4 = du_params'45'buf_1706 v4
du_params'45'buf_1706 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_params'45'buf_1706 v0
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
         (coe
            MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
            (coe
               MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
         (coe
            MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
            (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
         (coe
            MAlonzo.Code.Data.List.Base.du_length_268
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
         (coe
            du_bs'45'acc_1666
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_732
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Data.List.Base.du_foldr_216
                     (let v1 = \ v1 -> addInt (coe (1 :: Integer)) (coe v1) in
                      coe (coe (\ v2 -> v1)))
                     (coe (0 :: Integer))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))))
         (coe
            MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
            (coe
               MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
               (coe
                  MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
            (coe
               MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
               (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
            (coe (1 :: Integer))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_916
                  (coe v0)))))
-- Once.LinCore.VCode.Emit.Placed.Sizes.block-buf
d_block'45'buf_1714 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  T_BlockIn_344 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_block'45'buf_1714 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_block'45'buf_1714 v4 v6
du_block'45'buf_1714 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_BlockIn_344 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_block'45'buf_1714 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe
         du_bs'45'block_1682
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_732
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))))
            (coe
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_248 (coe v0)))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_880
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))))))
         (coe v1))
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
         (coe
            MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
            (coe
               MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
         (coe
            MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
            (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
         (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_916
               (coe v0))))
-- Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos
d_buf'45'pos_1722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_buf'45'pos_1722 ~v0 ~v1 ~v2 ~v3 v4 = du_buf'45'pos_1722 v4
du_buf'45'pos_1722 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_buf'45'pos_1722 v0
  = coe
      MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
      (coe
         MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
         (coe
            MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
      (coe
         MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
         (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
      (coe (1 :: Integer))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_916
            (coe v0)))
-- Once.LinCore.VCode.Emit.Placed.Sizes.code-buf
d_code'45'buf_1730 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_code'45'buf_1730 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_code'45'buf_1730 v4 v5 v6
du_code'45'buf_1730 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_code'45'buf_1730 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe du_buf'45'suffix_1644 (coe v1) (coe v3))
             (coe du_entry'45'buf_1700 (coe v0))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> coe
                           MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                           (coe du_buf'45'suffix_1644 (coe v1) (coe v7))
                           (coe du_block'45'buf_1714 (coe v0) (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.ins-buf
d_ins'45'buf_1750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_ins'45'buf_1750 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_ins'45'buf_1750 v4 v5 v6 v7
du_ins'45'buf_1750 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_ins'45'buf_1750 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe du_buf'45'head_1656 (coe v1) (coe v2))
      (coe
         du_code'45'buf_1730 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
            (coe v2))
         (coe v3))
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-suffix
d_rets'45'suffix_1764 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_324 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_rets'45'suffix_1764 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_rets'45'suffix_1764 v4 v6
du_rets'45'suffix_1764 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_324 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_rets'45'suffix_1764 v0 v1
  = case coe v1 of
      C_here_330
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970 (coe v0))
      C_there_338 v2 v5
        -> coe
             du_rets'45'suffix_1764
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                (coe v0))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-acc
d_rets'45'acc_1776 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_rets'45'acc_1776 ~v0 ~v1 ~v2 ~v3 v4 v5
  = du_rets'45'acc_1776 v4 v5
du_rets'45'acc_1776 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_rets'45'acc_1776 v0 v1
  = case coe v0 of
      []
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe du_rets'45'acc_1776 (coe v3) (coe v1))
             (coe
                MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                (coe
                   MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                   (coe
                      MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                (coe
                   MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                   (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
                (coe
                   MAlonzo.Code.Data.List.Base.du_foldr_216
                   (coe
                      (\ v4 ->
                         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))))
                   (coe v1) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-block
d_rets'45'block_1796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  T_BlockIn_344 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_rets'45'block_1796 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_rets'45'block_1796 v5 v6 v7
du_rets'45'block_1796 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  T_BlockIn_344 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_rets'45'block_1796 v0 v1 v2
  = case coe v0 of
      (:) v3 v4
        -> case coe v2 of
             C_bhere_352
               -> coe
                    MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'x_2924
                    (coe
                       MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                       (coe
                          MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                    (coe
                       MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                       (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
                    (coe
                       MAlonzo.Code.Data.List.Base.du_foldr_216
                       (coe
                          (\ v6 ->
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                                  (coe
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6)))))
                       (coe v1) (coe v4))
             C_bthere_358 v7
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                    (coe du_rets'45'block_1796 (coe v4) (coe v1) (coe v7))
                    (coe
                       MAlonzo.Code.Algebra.Construct.NaturalChoice.MinOp.du_x'8851'y'8804'y_2950
                       (coe
                          MAlonzo.Code.Relation.Binary.Construct.Flip.EqAndOrd.du_totalPreorder_760
                          (coe
                             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'totalPreorder_2962))
                       (coe
                          MAlonzo.Code.Algebra.Construct.NaturalChoice.Base.du_MaxOp'8658'MinOp_186
                          (coe MAlonzo.Code.Data.Nat.Properties.d_'8852''45'operator_4582))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
                       (coe
                          MAlonzo.Code.Data.List.Base.du_foldr_216
                          (coe
                             (\ v8 ->
                                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                  (coe
                                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                        (coe v8)))))
                          (coe v1) (coe v4)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.code-rets
d_code'45'rets_1816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_code'45'rets_1816 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_code'45'rets_1816 v4 v5 v6
du_code'45'rets_1816 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_code'45'rets_1816 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe du_rets'45'suffix_1764 (coe v1) (coe v3))
             (coe
                du_rets'45'acc_1776
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0))))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> coe
                           MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                           (coe du_rets'45'suffix_1764 (coe v1) (coe v7))
                           (coe
                              du_rets'45'block_1796
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_252 (coe v0))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_970
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_250 (coe v0)))
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.t-true
d_t'45'true_1832 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_t'45'true_1832 = erased
-- Once.LinCore.VCode.Emit.Placed.Sizes.tf-elim
d_tf'45'elim_1836 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_tf'45'elim_1836 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_tf'45'elim_1836
du_tf'45'elim_1836 :: AgdaAny
du_tf'45'elim_1836 = MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.regs-up-go
d_regs'45'up'45'go_1844 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_regs'45'up'45'go_1844 = erased
-- Once.LinCore.VCode.Emit.Placed.Sizes.regs-up
d_regs'45'up_1870 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_regs'45'up_1870 = erased
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-keeps
d_rets'45'keeps_1884 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_876 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rets'45'keeps_1884 = erased
