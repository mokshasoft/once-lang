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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_blockAt_54 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1050 v5 v6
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_callS_56 ~v0 = du_callS_56
du_callS_56 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_callS_56 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_callS_1140 v0 v2 v4 v5 v6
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_jumpS_66 ~v0 = du_jumpS_66
du_jumpS_66 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_jumpS_66 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_jumpS_1160 v2 v5 v6 v7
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_retS_70 ~v0 = du_retS_70
du_retS_70 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_retS_70 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_retS_1172 v2 v5 v6 v7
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_stepS_72 ~v0 = du_stepS_72
du_stepS_72 ::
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_stepS_72 v0 v1 v2 v3 v4 v5 v6
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepS_1220 v0 v2 v3 v4 v5
      v6
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.sblocks
d_sblocks_84 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_sblocks_84 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sblocks_1078 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.scode
d_scode_86 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_scode_86 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_scode_1082 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.senv
d_senv_88 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_88 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_senv_1080 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.sframe
d_sframe_90 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 -> Integer
d_sframe_90 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sframe_1076 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.Susp.sres
d_sres_92 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 -> [AgdaAny]
d_sres_92 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sres_1084 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.blocks
d_blocks_96 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_96 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1104 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.code
d_code_98 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_98 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1106 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.env
d_env_100 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_100 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1108 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.frame
d_frame_102 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> Integer
d_frame_102 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1102 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.stack
d_stack_104 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064]
d_stack_104 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1112 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Machine.VState.vmem
d_vmem_106 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358
d_vmem_106 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1110 (coe v0)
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
-- Once.LinCore.VCode.Emit.Placed._.VFun.arms
d_arms_224 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_224 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.blocks
d_blocks_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.entry
d_entry_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.frame
d_frame_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.name
d_name_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.VFun.retw
d_retw_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Emit.Placed._.Headed
d_Headed_294 a0 a1 a2 = ()
-- Once.LinCore.VCode.Emit.Placed.Suffix
d_Suffix_326 a0 a1 a2 a3 = ()
data T_Suffix_326
  = C_here_332 |
    C_there_340 MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
                T_Suffix_326
-- Once.LinCore.VCode.Emit.Placed.BlockIn
d_BlockIn_346 a0 a1 a2 a3 = ()
data T_BlockIn_346 = C_bhere_354 | C_bthere_360 T_BlockIn_346
-- Once.LinCore.VCode.Emit.Placed.Pos
d_Pos_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_Pos_364 = erased
-- Once.LinCore.VCode.Emit.Placed.PlacedIn
d_PlacedIn_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_PlacedIn_374 = erased
-- Once.LinCore.VCode.Emit.Placed.pos-tail
d_pos'45'tail_390 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_pos'45'tail_390 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_pos'45'tail_390 v3 v5
du_pos'45'tail_390 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_pos'45'tail_390 v0 v1
  = case coe v1 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2
        -> coe
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_there_340 v0 v2)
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
                                 (coe C_there_340 v0 v6)))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.prevS
d_prevS_406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_326 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_prevS_406 ~v0 ~v1 ~v2 ~v3 v4 = du_prevS_406 v4
du_prevS_406 ::
  T_Suffix_326 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_prevS_406 v0
  = case coe v0 of
      C_here_332 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_there_340 v1 v4
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.prevP
d_prevP_418 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  () ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
d_prevP_418 ~v0 ~v1 ~v2 ~v3 v4 = du_prevP_418 v4
du_prevP_418 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26
du_prevP_418 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> coe du_prevS_406 (coe v1)
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
                      -> coe du_prevS_406 (coe v5)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp
d_Susp_442 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState
d_VState_446 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Emit.Placed.Placed._.blockAt
d_blockAt_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
d_blockAt_450 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_blockAt_450
du_blockAt_450 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212
du_blockAt_450
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1050
-- Once.LinCore.VCode.Emit.Placed.Placed._.callS
d_callS_452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_callS_452 ~v0 v1 ~v2 v3 ~v4 v5 ~v6 = du_callS_452 v1 v3 v5
du_callS_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_callS_452 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_callS_1140 (coe v0)
      (coe v1) (coe v2)
-- Once.LinCore.VCode.Emit.Placed.Placed._.jumpS
d_jumpS_460 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_jumpS_460 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_jumpS_460 v3
du_jumpS_460 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_jumpS_460 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_jumpS_1160 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.retS
d_retS_462 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_retS_462 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 = du_retS_462 v3
du_retS_462 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_retS_462 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_retS_1172 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.stepS
d_stepS_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_stepS_464 ~v0 v1 ~v2 v3 v4 v5 ~v6 = du_stepS_464 v1 v3 v4 v5
du_stepS_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_stepS_464 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepS_1220 (coe v0)
      (coe v1) (coe v2) (coe v3)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.sblocks
d_sblocks_472 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_sblocks_472 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sblocks_1078 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.scode
d_scode_474 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_scode_474 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_scode_1082 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.senv
d_senv_476 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_476 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_senv_1080 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.sframe
d_sframe_478 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 -> Integer
d_sframe_478 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sframe_1076 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.Susp.sres
d_sres_480 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 -> [AgdaAny]
d_sres_480 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_sres_1084 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.blocks
d_blocks_484 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_484 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1104 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.code
d_code_486 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_486 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1106 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.env
d_env_488 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_488 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1108 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.frame
d_frame_490 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> Integer
d_frame_490 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1102 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.stack
d_stack_492 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064]
d_stack_492 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1112 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed._.VState.vmem
d_vmem_494 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358
d_vmem_494 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1110 (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Placed.SPlaced
d_SPlaced_518 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064 -> ()
d_SPlaced_518 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed
d_Placed_526 a0 a1 a2 a3 a4 a5 a6 a7 = ()
data T_Placed_526
  = C_placed_542 MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
                 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                 MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed.F
d_F_536 ::
  T_Placed_526 -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_F_536 v0
  = case coe v0 of
      C_placed_542 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed.at
d_at_538 :: T_Placed_526 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_at_538 v0
  = case coe v0 of
      C_placed_542 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.Placed.stk
d_stk_540 ::
  T_Placed_526 -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_stk_540 v0
  = case coe v0 of
      C_placed_542 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.ifP
d_ifP_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> ()) ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_ifP_552 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 v12
  = du_ifP_552 v8 v11 v12
du_ifP_552 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_ifP_552 v0 v1 v2 = if coe v0 then coe v1 else coe v2
-- Once.LinCore.VCode.Emit.Placed.Placed.maybeP
d_maybeP_578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  () ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> ()) ->
  (AgdaAny ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Maybe AgdaAny ->
  (AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
d_maybeP_578 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12
             v13
  = du_maybeP_578 v11 v12 v13
du_maybeP_578 ::
  Maybe AgdaAny ->
  (AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  AgdaAny -> AgdaAny
du_maybeP_578 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3 -> coe v1 v3 erased
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.blockAt-in
d_blockAt'45'in_600 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_BlockIn_346
d_blockAt'45'in_600 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10
  = du_blockAt'45'in_600 v7 v8
du_blockAt'45'in_600 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> T_BlockIn_346
du_blockAt'45'in_600 v0 v1
  = case coe v0 of
      (:) v2 v3
        -> case coe v1 of
             0 -> coe C_bhere_354
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe C_bthere_360 (coe du_blockAt'45'in_600 (coe v3) (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.same
d_same_634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  T_Placed_526 -> T_Placed_526
d_same_634 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
           ~v13 ~v14 ~v15 v16
  = du_same_634 v16
du_same_634 :: T_Placed_526 -> T_Placed_526
du_same_634 v0 = coe v0
-- Once.LinCore.VCode.Emit.Placed.Placed.next
d_next_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  T_Placed_526 -> T_Placed_526
d_next_662 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 v17
  = du_next_662 v10 v17
du_next_662 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  T_Placed_526 -> T_Placed_526
du_next_662 v0 v1
  = case coe v1 of
      C_placed_542 v2 v3 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    C_placed_542 (coe v2)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v5)
                       (coe du_pos'45'tail_390 (coe v0) (coe v6)))
                    (coe v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.jumpP
d_jumpP_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer -> [AgdaAny] -> T_Placed_526 -> T_Placed_526
d_jumpP_678 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 v10
  = du_jumpP_678 v7 v8 v9 v10
du_jumpP_678 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer -> [AgdaAny] -> T_Placed_526 -> T_Placed_526
du_jumpP_678 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v4 v5 v6 v7 v8 v9
        -> case coe v3 of
             C_placed_542 v10 v11 v12
               -> case coe v11 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v13 v14
                      -> coe
                           du_maybeP_578
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1050 (coe v5)
                              (coe v1))
                           (coe
                              (\ v15 v16 ->
                                 coe
                                   du_maybeP_578
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v7)
                                      (coe v2))
                                   (coe
                                      (\ v17 v18 ->
                                         coe
                                           C_placed_542 (coe v10)
                                           (coe
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v13)
                                              (coe
                                                 MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                                                 (coe
                                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                    (coe v15)
                                                    (coe
                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                       (coe du_blockAt'45'in_600 (coe v5) (coe v1))
                                                       (coe C_here_332)))))
                                           (coe v12)))
                                   (coe v3)))
                           (coe v3)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.callP
d_callP_732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  [AgdaAny] -> T_Placed_526 -> T_Placed_526
d_callP_732 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12
            ~v13 v14 ~v15 ~v16 v17
  = du_callP_732 v9 v14 v17
du_callP_732 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_Placed_526 -> T_Placed_526
du_callP_732 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v2 of
             C_placed_542 v4 v5 v6
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                      -> coe
                           C_placed_542 (coe v3)
                           (coe
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                              (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 (coe C_here_332)))
                           (coe
                              MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60
                              (coe
                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                                 (coe
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v7)
                                    (coe du_pos'45'tail_390 (coe v0) (coe v8))))
                              v6)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.retP
d_retP_768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  T_Placed_526 -> T_Placed_526
d_retP_768 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
           v13 v14 v15
  = du_retP_768 v12 v13 v14 v15
du_retP_768 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  T_Placed_526 -> T_Placed_526
du_retP_768 v0 v1 v2 v3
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
                                -> coe C_placed_542 (coe v11) (coe v12) (coe v10)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> MAlonzo.RTE.mazUnreachableError
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.step
d_step_816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  T_Placed_526 -> T_Placed_526
d_step_816 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8
  = du_step_816 v1 v6 v7 v8
du_step_816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  T_Placed_526 -> T_Placed_526
du_step_816 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v4 v5 v6 v7 v8 v9
        -> case coe v6 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v10 v11
               -> coe
                    du_stepH_840 (coe v0) (coe v1) (coe v7) (coe v8) (coe v10)
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_522
                       (coe v10))
                    (coe v3)
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v10 v11
               -> coe
                    du_ifP_552
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v8)))
                    (coe v3) (coe du_jumpP_678 (coe v2) (coe v10) (coe v11) (coe v3))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v10 v11 v12 v13 v14
               -> coe
                    du_ifP_552
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v8)))
                    (coe v3)
                    (coe
                       du_maybeP_578 (coe v7 v10)
                       (coe
                          (\ v15 v16 ->
                             coe
                               du_maybeP_578
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                  (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v15)))
                               (coe
                                  (\ v17 v18 ->
                                     coe
                                       du_ifP_552 (coe v17)
                                       (coe du_jumpP_678 (coe v2) (coe v11) (coe v12) (coe v3))
                                       (coe du_jumpP_678 (coe v2) (coe v13) (coe v14) (coe v3))))
                               (coe v3)))
                       (coe v3))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v10
               -> coe
                    du_ifP_552
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v8)))
                    (coe v3)
                    (coe
                       du_retP_768 (coe v9)
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v7)
                          (coe v10))
                       (coe d_stk_540 (coe v3)) (coe v3))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
               -> coe
                    du_ifP_552
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v8)))
                    (coe v3) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.stepH
d_stepH_840 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  T_Placed_526 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  T_Placed_526 -> T_Placed_526
d_stepH_840 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 v11 v12 ~v13
            ~v14 v15 v16 v17
  = du_stepH_840 v1 v6 v11 v12 v15 v16 v17
du_stepH_840 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  T_Placed_526 -> T_Placed_526
du_stepH_840 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'call_494
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcall_112 v10 v11 v12
               -> coe
                    du_ifP_552
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v3)))
                    (coe v6)
                    (coe
                       du_maybeP_578
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v2)
                          (coe v11))
                       (coe
                          (\ v13 v14 ->
                             coe
                               du_callP_732 (coe v4)
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1040 (coe v1)
                                  (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                               (coe v6)))
                       (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'callt_502
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallt_184 v10 v11 v12
               -> coe
                    du_ifP_552
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v3)))
                    (coe v6)
                    (coe
                       du_maybeP_578
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v2)
                          (coe v11))
                       (coe
                          (\ v13 v14 ->
                             coe
                               du_callP_732 (coe v4)
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1040 (coe v1)
                                  (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                               (coe v6)))
                       (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'callc_512
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcallc_122 v11 v12 v13 v14
               -> coe
                    du_ifP_552
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v3)))
                    (coe v6)
                    (coe
                       du_maybeP_578 (coe v2 v11)
                       (coe
                          (\ v15 v16 ->
                             coe
                               du_maybeP_578
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v2)
                                  (coe v13))
                               (coe
                                  (\ v17 v18 ->
                                     coe
                                       du_maybeP_578
                                       (coe
                                          MAlonzo.Code.Once.LinCore.VCode.Syntax.du_codeEntry_1208
                                          (coe
                                             MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_376
                                             (coe v0)
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                                                      (coe
                                                         MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                      (coe v12)))
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                             (coe
                                                MAlonzo.Code.Once.LinCore.VCode.Syntax.du_withI_386
                                                (coe v15) (coe v3))))
                                       (coe
                                          (\ v19 v20 ->
                                             coe
                                               du_callP_732 (coe v4)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1040
                                                  (coe v1) (coe v19))
                                               (coe v6)))
                                       (coe v6)))
                               (coe v6)))
                       (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.C_hd'45'straight_516
        -> coe
             du_ifP_552
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v3)))
             (coe v6) (coe du_next_662 (coe v4) (coe v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.At
d_At_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> ()
d_At_964 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.Stays
d_Stays_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_Stays_970 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.jumpA
d_jumpA_1036 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jumpA_1036 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_jumpA_1036 v8 v9 v10 v11
du_jumpA_1036 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jumpA_1036 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v4 v5 v6 v7 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_maybeP_578
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1050 (coe v5)
                       (coe v1))
                    (coe
                       (\ v12 v13 ->
                          coe
                            du_maybeP_578
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v7)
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
                                             (coe du_blockAt'45'in_600 (coe v5) (coe v1))
                                             (coe C_here_332))))))
                            (coe v3)))
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.stay
d_stay_1072 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stay_1072 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_stay_1072 v8 v9
du_stay_1072 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stay_1072 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v2 v3 v4 v5 v6 v7
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
               -> case coe v1 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           (\ v12 ->
                              coe
                                du_go_1100 (coe v6) erased (coe v8)
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_522
                                   (coe v8))
                                (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v8 v9
               -> coe
                    (\ v10 ->
                       coe
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v6)))
                         (coe v1) (coe du_jumpA_1036 (coe v0) (coe v8) (coe v9) (coe v1)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v8 v9 v10 v11 v12
               -> coe
                    (\ v13 ->
                       coe
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v6)))
                         (coe v1)
                         (coe
                            du_maybeP_578 (coe v5 v8)
                            (coe
                               (\ v14 v15 ->
                                  coe
                                    du_maybeP_578
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v14)))
                                    (coe
                                       (\ v16 v17 ->
                                          coe
                                            du_ifP_552 (coe v16)
                                            (coe du_jumpA_1036 (coe v0) (coe v9) (coe v10) (coe v1))
                                            (coe
                                               du_jumpA_1036 (coe v0) (coe v11) (coe v12)
                                               (coe v1))))
                                    (coe v1)))
                            (coe v1)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_206 v8
               -> coe (\ v9 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_208
               -> coe
                    (\ v8 ->
                       coe
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v6)))
                         (coe v1) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.go
d_go_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1100 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          v13 ~v14 v15 ~v16 v17 v18 v19 ~v20
  = du_go_1100 v13 v15 v17 v18 v19
du_go_1100 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1100 v0 v1 v2 v3 v4
  = coe
      seq (coe v3)
      (coe
         du_ifP_552
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v0)))
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v4))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
            (coe du_pos'45'tail_390 (coe v2) (coe v4))))
-- Once.LinCore.VCode.Emit.Placed.Placed.AtS
d_AtS_1192 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> ()
d_AtS_1192 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.jumpAS
d_jumpAS_1208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jumpAS_1208 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11
  = du_jumpAS_1208 v8 v9 v10 v11
du_jumpAS_1208 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jumpAS_1208 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v4 v5 v6 v7 v8 v9
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
               -> coe
                    du_maybeP_578
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1050 (coe v5)
                       (coe v1))
                    (coe
                       (\ v12 v13 ->
                          coe
                            du_maybeP_578
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v7)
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
                                                (coe du_blockAt'45'in_600 (coe v5) (coe v1))
                                                (coe C_here_332)))))
                                    erased))
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)))
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed.stayS
d_stayS_1244 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stayS_1244 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9
  = du_stayS_1244 v8 v9
du_stayS_1244 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stayS_1244 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v2 v3 v4 v5 v6 v7
        -> case coe v4 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v8 v9
               -> case coe v1 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                      -> coe
                           (\ v12 ->
                              coe
                                du_go_1272 (coe v6) erased (coe v8)
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_522
                                   (coe v8))
                                (coe v11))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v8 v9
               -> coe
                    (\ v10 ->
                       coe
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v6)))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
                         (coe du_jumpAS_1208 (coe v0) (coe v8) (coe v9) (coe v1)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v8 v9 v10 v11 v12
               -> coe
                    (\ v13 ->
                       coe
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v6)))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
                         (coe
                            du_maybeP_578 (coe v5 v8)
                            (coe
                               (\ v14 v15 ->
                                  coe
                                    du_maybeP_578
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v14)))
                                    (coe
                                       (\ v16 v17 ->
                                          coe
                                            du_ifP_552 (coe v16)
                                            (coe
                                               du_jumpAS_1208 (coe v0) (coe v9) (coe v10) (coe v1))
                                            (coe
                                               du_jumpAS_1208 (coe v0) (coe v11) (coe v12)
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
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v6)))
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.go
d_go_1272 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1272 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          v13 ~v14 v15 ~v16 v17 v18 v19 ~v20
  = du_go_1272 v13 v15 v17 v18 v19
du_go_1272 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1272 v0 v1 v2 v3 v4
  = coe
      seq (coe v3)
      (coe
         du_ifP_552
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v4))
            erased)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
               (coe du_pos'45'tail_390 (coe v2) (coe v4)))
            erased))
-- Once.LinCore.VCode.Emit.Placed.Placed.AtG
d_AtG_1364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> ()
d_AtG_1364 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed.Past
d_Past_1376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()
d_Past_1376 = erased
-- Once.LinCore.VCode.Emit.Placed.Placed._.past-tail
d_past'45'tail_1406 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny -> AgdaAny
d_past'45'tail_1406 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                    ~v11 v12 v13
  = du_past'45'tail_1406 v12 v13
du_past'45'tail_1406 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> AgdaAny -> AgdaAny
du_past'45'tail_1406 v0 v1
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v2 -> coe v1
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe seq (coe v4) (coe v1)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Placed._.jumpAG
d_jumpAG_1430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_jumpAG_1430 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 v12
              v13 v14
  = du_jumpAG_1430 v8 v10 v11 v12 v13 v14
du_jumpAG_1430 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  [AgdaAny] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_jumpAG_1430 v0 v1 v2 v3 v4 v5
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v6 v7 v8 v9 v10 v11
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
               -> coe
                    du_maybeP_578
                    (coe
                       MAlonzo.Code.Once.LinCore.VCode.Syntax.du_blockAt_1050 (coe v7)
                       (coe v2))
                    (coe
                       (\ v14 v15 ->
                          coe
                            du_maybeP_578
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Syntax.du_gets_344 (coe v9)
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
                                                   (coe du_blockAt'45'in_600 (coe v7) (coe v2))
                                                   (coe C_here_332)))))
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
d_stayG_1470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  (Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
   MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> ()) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stayG_1470 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11 ~v12
  = du_stayG_1470 v8 v10 v11
du_stayG_1470 ::
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> AgdaAny) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stayG_1470 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vstate_1114 v3 v4 v5 v6 v7 v8
        -> case coe v5 of
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 v9 v10
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v11 v12
                      -> coe
                           (\ v13 v14 ->
                              coe
                                du_go_1506 v7 erased v9
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.du_headed_522
                                   (coe v9))
                                v12 v13 v14)
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_196 v9 v10
               -> coe
                    (\ v11 v12 ->
                       coe
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v7)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased)
                            (coe v11))
                         (coe
                            du_jumpAG_1430 (coe v0) (coe v1) (coe v9) (coe v10) (coe v2)
                            (coe v11)))
             MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_204 v9 v10 v11 v12 v13
               -> coe
                    (\ v14 v15 ->
                       coe
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v7)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) erased)
                            (coe v14))
                         (coe
                            du_maybeP_578 (coe v6 v9)
                            (coe
                               (\ v16 v17 ->
                                  coe
                                    du_maybeP_578
                                    (coe
                                       MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                                       (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v16)))
                                    (coe
                                       (\ v18 v19 ->
                                          coe
                                            du_ifP_552 (coe v18)
                                            (coe
                                               du_jumpAG_1430 (coe v0) (coe v1) (coe v10) (coe v11)
                                               (coe v2) (coe v14))
                                            (coe
                                               du_jumpAG_1430 (coe v0) (coe v1) (coe v12) (coe v13)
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
                         du_ifP_552
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v7)))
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
d_go_1506 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny ->
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1506 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 v15 ~v16 v17 ~v18 ~v19 ~v20 ~v21 v22 v23 v24 ~v25
  = du_go_1506 v15 v17 v22 v23 v24
du_go_1506 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Machine.Straight.T_Headed_484 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  AgdaAny -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1506 v0 v1 v2 v3 v4
  = coe
      seq (coe v3)
      (coe
         (\ v5 v6 ->
            coe
              du_ifP_552
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_364 (coe v0)))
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
                       (coe du_pos'45'tail_390 (coe v2) (coe v4)))
                    erased)
                 (coe du_past'45'tail_1406 (coe v4) (coe v6)))))
-- Once.LinCore.VCode.Emit.Placed.Sizes._.bufI
d_bufI_1626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
d_bufI_1626 ~v0 ~v1 ~v2 ~v3 = du_bufI_1626
du_bufI_1626 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Integer
du_bufI_1626
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufI_852
-- Once.LinCore.VCode.Emit.Placed.Sizes._.bufOf
d_bufOf_1628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_bufOf_1628 ~v0 ~v1 ~v2 ~v3 = du_bufOf_1628
du_bufOf_1628 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_bufOf_1628
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufOf_2444
-- Once.LinCore.VCode.Emit.Placed.Sizes._.inRegsN
d_inRegsN_1630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer -> Bool
d_inRegsN_1630 ~v0 ~v1 v2 ~v3 = du_inRegsN_1630 v2
du_inRegsN_1630 :: Integer -> Integer -> Bool
du_inRegsN_1630 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_inRegsN_964
      (coe v0)
-- Once.LinCore.VCode.Emit.Placed.Sizes._.retsC
d_retsC_1632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
d_retsC_1632 ~v0 ~v1 ~v2 ~v3 = du_retsC_1632
du_retsC_1632 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 -> Integer
du_retsC_1632
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
-- Once.LinCore.VCode.Emit.Placed.Sizes._.retsF
d_retsF_1634 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retsF_1634 ~v0 ~v1 ~v2 ~v3 = du_retsF_1634
du_retsF_1634 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
du_retsF_1634
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsF_994
-- Once.LinCore.VCode.Emit.Placed.Sizes._.sizeBs
d_sizeBs_1636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeBs_1636 ~v0 ~v1 ~v2 ~v3 = du_sizeBs_1636
du_sizeBs_1636 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeBs_1636
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeBs_906
-- Once.LinCore.VCode.Emit.Placed.Sizes._.sizeC
d_sizeC_1638 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sizeC_1638 ~v0 ~v1 ~v2 ~v3 = du_sizeC_1638
du_sizeC_1638 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sizeC_1638
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
-- Once.LinCore.VCode.Emit.Placed.Sizes.buf-suffix
d_buf'45'suffix_1646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_326 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_buf'45'suffix_1646 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_buf'45'suffix_1646 v4 v6
du_buf'45'suffix_1646 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_326 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_buf'45'suffix_1646 v0 v1
  = case coe v1 of
      C_here_332
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                   (coe v0)))
      C_there_340 v2 v5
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
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufI_852 (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                      (coe v0))))
             (coe
                du_buf'45'suffix_1646
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                   (coe v0))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.buf-head
d_buf'45'head_1658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_buf'45'head_1658 ~v0 ~v1 ~v2 ~v3 v4 v5
  = du_buf'45'head_1658 v4 v5
du_buf'45'head_1658 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_buf'45'head_1658 v0 v1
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
         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_bufI_852 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
            (coe v1)))
-- Once.LinCore.VCode.Emit.Placed.Sizes.bs-acc
d_bs'45'acc_1668 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bs'45'acc_1668 ~v0 ~v1 ~v2 ~v3 v4 v5 = du_bs'45'acc_1668 v4 v5
du_bs'45'acc_1668 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_bs'45'acc_1668 v0 v1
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
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))
             (coe
                du_bs'45'acc_1668 (coe v3)
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe
                      MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                      (coe
                         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                         (coe
                            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_734
                            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v2)))
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                            (coe
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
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
                               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))))
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.bs-block
d_bs'45'block_1684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_BlockIn_346 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_bs'45'block_1684 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bs'45'block_1684 v5 v6 v7
du_bs'45'block_1684 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  T_BlockIn_346 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_bs'45'block_1684 v0 v1 v2
  = case coe v0 of
      (:) v3 v4
        -> case coe v2 of
             C_bhere_354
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
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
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
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
                    (coe
                       du_bs'45'acc_1668 (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                             (coe
                                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_734
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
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
                                      MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                                      (coe
                                         MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                         (coe v3)))))
                             (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1)))))
             C_bthere_360 v7
               -> coe
                    du_bs'45'block_1684 (coe v4)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                             (coe
                                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_734
                                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_220 (coe v3)))
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                (coe
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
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
                                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                                   (coe
                                      MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))))
                          (coe MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30 (coe v1))))
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.entry-buf
d_entry'45'buf_1702 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_entry'45'buf_1702 ~v0 ~v1 ~v2 ~v3 v4 = du_entry'45'buf_1702 v4
du_entry'45'buf_1702 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_entry'45'buf_1702 v0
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
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
         (coe
            du_bs'45'acc_1668
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_734
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))))
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Data.List.Base.du_foldr_216
                     (let v1 = \ v1 -> addInt (coe (1 :: Integer)) (coe v1) in
                      coe (coe (\ v2 -> v1)))
                     (coe (0 :: Integer))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))))))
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
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_918
                  (coe v0)))))
-- Once.LinCore.VCode.Emit.Placed.Sizes.params-buf
d_params'45'buf_1708 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_params'45'buf_1708 ~v0 ~v1 ~v2 ~v3 v4 = du_params'45'buf_1708 v4
du_params'45'buf_1708 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_params'45'buf_1708 v0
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
            (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))))
      (coe
         MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
         (coe
            du_bs'45'acc_1668
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_734
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))))
               (coe
                  MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                  (coe
                     MAlonzo.Code.Data.List.Base.du_foldr_216
                     (let v1 = \ v1 -> addInt (coe (1 :: Integer)) (coe v1) in
                      coe (coe (\ v2 -> v1)))
                     (coe (0 :: Integer))
                     (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                        (coe
                           MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))))))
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
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_918
                  (coe v0)))))
-- Once.LinCore.VCode.Emit.Placed.Sizes.block-buf
d_block'45'buf_1716 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  T_BlockIn_346 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_block'45'buf_1716 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_block'45'buf_1716 v4 v6
du_block'45'buf_1716 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  T_BlockIn_346 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_block'45'buf_1716 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe
         du_bs'45'block_1684
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_maxN_734
                  (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))))
            (coe
               MAlonzo.Code.Data.Nat.Base.d__'8852'__208
               (coe
                  MAlonzo.Code.Data.List.Base.du_length_268
                  (MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)))
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeC_882
                     (coe
                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0))))))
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
               MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_918
               (coe v0))))
-- Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos
d_buf'45'pos_1724 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_buf'45'pos_1724 ~v0 ~v1 ~v2 ~v3 v4 = du_buf'45'pos_1724 v4
du_buf'45'pos_1724 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_buf'45'pos_1724 v0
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
            MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_sizeF_918
            (coe v0)))
-- Once.LinCore.VCode.Emit.Placed.Sizes.code-buf
d_code'45'buf_1732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_code'45'buf_1732 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_code'45'buf_1732 v4 v5 v6
du_code'45'buf_1732 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_code'45'buf_1732 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe du_buf'45'suffix_1646 (coe v1) (coe v3))
             (coe du_entry'45'buf_1702 (coe v0))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> coe
                           MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                           (coe du_buf'45'suffix_1646 (coe v1) (coe v7))
                           (coe du_block'45'buf_1716 (coe v0) (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.ins-buf
d_ins'45'buf_1752 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_ins'45'buf_1752 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7
  = du_ins'45'buf_1752 v4 v5 v6 v7
du_ins'45'buf_1752 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_ins'45'buf_1752 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
      (coe du_buf'45'head_1658 (coe v1) (coe v2))
      (coe
         du_code'45'buf_1732 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v1)
            (coe v2))
         (coe v3))
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-suffix
d_rets'45'suffix_1766 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_326 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_rets'45'suffix_1766 ~v0 ~v1 ~v2 ~v3 v4 ~v5 v6
  = du_rets'45'suffix_1766 v4 v6
du_rets'45'suffix_1766 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  T_Suffix_326 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_rets'45'suffix_1766 v0 v1
  = case coe v1 of
      C_here_332
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972 (coe v0))
      C_there_340 v2 v5
        -> coe
             du_rets'45'suffix_1766
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__192 (coe v2)
                (coe v0))
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-acc
d_rets'45'acc_1778 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_rets'45'acc_1778 ~v0 ~v1 ~v2 ~v3 v4 v5
  = du_rets'45'acc_1778 v4 v5
du_rets'45'acc_1778 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_rets'45'acc_1778 v0 v1
  = case coe v0 of
      []
        -> coe
             MAlonzo.Code.Data.Nat.Properties.d_'8804''45'refl_2900 (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe du_rets'45'acc_1778 (coe v3) (coe v1))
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
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v2)))
                (coe
                   MAlonzo.Code.Data.List.Base.du_foldr_216
                   (coe
                      (\ v4 ->
                         MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                           (coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v4)))))
                   (coe v1) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-block
d_rets'45'block_1798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  T_BlockIn_346 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_rets'45'block_1798 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_rets'45'block_1798 v5 v6 v7
du_rets'45'block_1798 ::
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212] ->
  Integer ->
  T_BlockIn_346 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_rets'45'block_1798 v0 v1 v2
  = case coe v0 of
      (:) v3 v4
        -> case coe v2 of
             C_bhere_354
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
                       MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                       (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
                    (coe
                       MAlonzo.Code.Data.List.Base.du_foldr_216
                       (coe
                          (\ v6 ->
                             MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                               (coe
                                  MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                                  (coe
                                     MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v6)))))
                       (coe v1) (coe v4))
             C_bthere_360 v7
               -> coe
                    MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                    (coe du_rets'45'block_1798 (coe v4) (coe v1) (coe v7))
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
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222 (coe v3)))
                       (coe
                          MAlonzo.Code.Data.List.Base.du_foldr_216
                          (coe
                             (\ v8 ->
                                MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                                  (coe
                                     MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                                     (coe
                                        MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_222
                                        (coe v8)))))
                          (coe v1) (coe v4)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.code-rets
d_code'45'rets_1818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_code'45'rets_1818 ~v0 ~v1 ~v2 ~v3 v4 v5 v6
  = du_code'45'rets_1818 v4 v5 v6
du_code'45'rets_1818 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_code'45'rets_1818 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3
        -> coe
             MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
             (coe du_rets'45'suffix_1766 (coe v1) (coe v3))
             (coe
                du_rets'45'acc_1778
                (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                   (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0))))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
                      -> coe
                           MAlonzo.Code.Data.Nat.Properties.du_'8804''45'trans_2908
                           (coe du_rets'45'suffix_1766 (coe v1) (coe v7))
                           (coe
                              du_rets'45'block_1798
                              (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0))
                              (coe
                                 MAlonzo.Code.Once.LinCore.VCode.Compile.Emit.du_retsC_972
                                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)))
                              (coe v6))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.t-true
d_t'45'true_1834 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_t'45'true_1834 = erased
-- Once.LinCore.VCode.Emit.Placed.Sizes.tf-elim
d_tf'45'elim_1838 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  () -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_tf'45'elim_1838 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_tf'45'elim_1838
du_tf'45'elim_1838 :: AgdaAny
du_tf'45'elim_1838 = MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Placed.Sizes.regs-up-go
d_regs'45'up'45'go_1846 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_regs'45'up'45'go_1846 = erased
-- Once.LinCore.VCode.Emit.Placed.Sizes.regs-up
d_regs'45'up_1872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_regs'45'up_1872 = erased
-- Once.LinCore.VCode.Emit.Placed.Sizes.rets-keeps
d_rets'45'keeps_1886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_928 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [Integer] ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rets'45'keeps_1886 = erased
