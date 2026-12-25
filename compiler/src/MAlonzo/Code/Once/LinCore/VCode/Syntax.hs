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

module MAlonzo.Code.Once.LinCore.VCode.Syntax where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Syntax._.Sig
d_Sig_12 a0 = ()
-- Once.LinCore.VCode.Syntax._.Sig.info
d_info_18 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_18 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Syntax._.Sig.sA
d_sA_20 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_20 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Syntax._.Sig.sB
d_sB_22 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_22 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Syntax.VIns
d_VIns_26 a0 a1 = ()
data T_VIns_26
  = C_vmov_34 AgdaAny AgdaAny | C_vld_42 AgdaAny AgdaAny Integer |
    C_vst_50 AgdaAny Integer AgdaAny |
    C_vaddr_58 AgdaAny AgdaAny Integer | C_valloc_64 AgdaAny Integer |
    C_vfree_70 AgdaAny Integer |
    C_vlit_76 MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48
              AgdaAny AgdaAny |
    C_vtag_82 AgdaAny Integer |
    C_vcode_86 AgdaAny MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_vop_94 MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 [AgdaAny]
             [AgdaAny] |
    C_vnz_100 AgdaAny AgdaAny | C_vz_106 AgdaAny AgdaAny |
    C_vcall_112 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 [AgdaAny]
                [AgdaAny] |
    C_vcallc_122 AgdaAny Integer [AgdaAny] [AgdaAny] |
    C_vfreec_130 AgdaAny AgdaAny Integer | C_vpush_134 AgdaAny |
    C_vpop_138 AgdaAny | C_vpushz_144 AgdaAny Integer |
    C_vtake_150 AgdaAny Integer | C_vgive_156 AgdaAny Integer |
    C_vbump_162 AgdaAny Integer | C_vbumpt_168 AgdaAny Integer |
    C_vfits_170 | C_vroom_174 Integer | C_vkeep_178 AgdaAny |
    C_vcallt_184 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
                 [AgdaAny] [AgdaAny]
-- Once.LinCore.VCode.Syntax.VCode
d_VCode_188 a0 a1 = ()
data T_VCode_188
  = C__'10814'__192 T_VIns_26 T_VCode_188 |
    C_jmp_196 Integer [AgdaAny] |
    C_brt_204 AgdaAny Integer [AgdaAny] Integer [AgdaAny] |
    C_ret_206 [AgdaAny] | C_leave_208
-- Once.LinCore.VCode.Syntax.VBlock
d_VBlock_212 a0 a1 = ()
data T_VBlock_212 = C_vblock_224 [AgdaAny] T_VCode_188
-- Once.LinCore.VCode.Syntax.VBlock.params
d_params_220 :: T_VBlock_212 -> [AgdaAny]
d_params_220 v0
  = case coe v0 of
      C_vblock_224 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VBlock.body
d_body_222 :: T_VBlock_212 -> T_VCode_188
d_body_222 v0
  = case coe v0 of
      C_vblock_224 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun
d_VFun_228 a0 a1 = ()
data T_VFun_228
  = C_vfun_256 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
               [AgdaAny] T_VCode_188 [T_VBlock_212] Integer
-- Once.LinCore.VCode.Syntax.VFun.name
d_name_244 ::
  T_VFun_228 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_244 v0
  = case coe v0 of
      C_vfun_256 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.frame
d_frame_246 :: T_VFun_228 -> Integer
d_frame_246 v0
  = case coe v0 of
      C_vfun_256 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.params
d_params_248 :: T_VFun_228 -> [AgdaAny]
d_params_248 v0
  = case coe v0 of
      C_vfun_256 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.entry
d_entry_250 :: T_VFun_228 -> T_VCode_188
d_entry_250 v0
  = case coe v0 of
      C_vfun_256 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.blocks
d_blocks_252 :: T_VFun_228 -> [T_VBlock_212]
d_blocks_252 v0
  = case coe v0 of
      C_vfun_256 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.retw
d_retw_254 :: T_VFun_228 -> Integer
d_retw_254 v0
  = case coe v0 of
      C_vfun_256 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.W
d_W_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  ()
d_W_292 = erased
-- Once.LinCore.VCode.Syntax.Step.Env
d_Env_294 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  ()
d_Env_294 = erased
-- Once.LinCore.VCode.Syntax.Step.set
d_set_296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_296 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_296 v3 v5 v6 v7 v8
du_set_296 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_296 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Syntax.Step.sets
d_sets_306 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
d_sets_306 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_306 v3 v5 v6 v7
du_sets_306 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_306 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_306 (coe v0)
                    (coe du_set_296 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.gets
d_gets_326 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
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
d_gets_326 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_326 v5 v6
du_gets_326 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_326 v0 v1
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v4 ->
                coe
                  MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                  (\ v5 ->
                     coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v4) (coe v5)))
                  (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                  (coe du_gets_326 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem
d_Mem_340 a0 a1 a2 a3 a4 = ()
data T_Mem_340
  = C_mem_350 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
-- Once.LinCore.VCode.Syntax.Step.Mem.loc
d_loc_346 ::
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_346 v0
  = case coe v0 of
      C_mem_350 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem.alloc
d_alloc_348 ::
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_348 v0
  = case coe v0 of
      C_mem_350 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.faultM
d_faultM_352 :: T_Mem_340 -> T_Mem_340
d_faultM_352 v0
  = case coe v0 of
      C_mem_350 v1 v2
        -> coe
             C_mem_350
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v1)))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.run
d_run_358 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_Mem_340 -> T_Mem_340
d_run_358 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_358 v1 v5 v6
du_run_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_Mem_340 -> T_Mem_340
du_run_358 v0 v1 v2
  = case coe v2 of
      C_mem_350 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1246 (coe v0)
                (coe v1) (coe v3) (coe v4))
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7004
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7004
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v3)))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withI
d_withI_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_withI_368 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_368 v5 v6
du_withI_368 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_withI_368 v0 v1
  = case coe v1 of
      C_mem_350 v2 v3
        -> coe
             C_mem_350
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.withO
d_withO_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_withO_370 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_370 v5 v6
du_withO_370 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_withO_370 v0 v1
  = case coe v1 of
      C_mem_350 v2 v3
        -> coe
             C_mem_350
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.outOf
d_outOf_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_384 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_384 v5
du_outOf_384 ::
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_384 v0
  = case coe v0 of
      C_mem_350 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.named
d_named_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_388 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_388 v3 v5 v6 v7
du_named_388 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_388 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_296 (coe v0) (coe v2) (coe v1) (coe du_outOf_384 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.use
d_use_398 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_340 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_340 -> AgdaAny) -> AgdaAny
d_use_398 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_398 v6 v7 v8 v9 v10
du_use_398 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_340 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_340 -> AgdaAny) -> AgdaAny
du_use_398 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_350
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                  (coe d_loc_346 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                  (coe d_loc_346 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                  (coe d_loc_346 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                  (coe d_loc_346 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                  (coe d_loc_346 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                  (coe d_loc_346 (coe v2))))
            (coe d_alloc_348 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Syntax.Step.bufIn
d_bufIn_410 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
d_bufIn_410 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_410 v1 v5 v6 v7
du_bufIn_410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
du_bufIn_410 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_410 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732 (coe v1)))
                (coe du_withO_370 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.bufOut
d_bufOut_424 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_424 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_424 v1 v5 v6 v7
du_bufOut_424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_424 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v3)
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      du_outOf_384
                      (coe
                         du_run_358 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_bufOut_424 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_358 (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732
                                     (coe v1)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v3)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_bufOut_424 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_358 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Syntax.Step.Kind
d_Kind_440 a0 a1 a2 a3 a4 = ()
data T_Kind_440 = C_k'45'reg_442 | C_k'45'mem_444 | C_k'45'none_446
-- Once.LinCore.VCode.Syntax.Step.kind
d_kind_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_440
d_kind_450 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_450 v6
du_kind_450 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_440
du_kind_450 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_446
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_446
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_442
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_442
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_444
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_444
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.argM
d_argM_452 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_440 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
d_argM_452 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_452 v1 v5 v6 v7
du_argM_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_440 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
du_argM_452 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_442
        -> case coe v2 of
             []
               -> coe
                    C_mem_350
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                          (coe d_loc_346 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                          (coe d_loc_346 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                          (coe d_loc_346 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                          (coe d_loc_346 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                          (coe d_loc_346 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                          (coe d_loc_346 (coe v3))))
                    (coe d_alloc_348 (coe v3))
             (:) v4 v5 -> coe du_withI_368 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_444
        -> coe
             du_run_358 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3744
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_446
        -> coe
             du_run_358 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3744
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansM
d_ansM_468 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_440 -> Integer -> T_Mem_340 -> T_Mem_340
d_ansM_468 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_468 v1 v5 v6 v7
du_ansM_468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_440 -> Integer -> T_Mem_340 -> T_Mem_340
du_ansM_468 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_442 -> coe v3
      C_k'45'mem_444
        -> coe
             du_run_358 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3744
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_446 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansOut
d_ansOut_482 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_440 ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_482 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_482 v1 v5 v6 v7 v8
du_ansOut_482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_440 ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_482 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_442
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_384 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_444
        -> coe du_bufOut_424 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_446
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.opRun
d_opRun_502 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_502 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_502 v1 v5 v6 v7 v8
du_opRun_502 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_502 v0 v1 v2 v3 v4
  = coe
      du_ansOut_482 (coe v0)
      (coe
         du_kind_450
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_358 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe
            du_ansM_468 (coe v0)
            (coe
               du_kind_450
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_452 (coe v0)
               (coe
                  du_kind_450
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_410 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Syntax.Step.pureS
d_pureS_522 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureS_522 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_pureS_522 v6
du_pureS_522 ::
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureS_522 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Step.wordsA
d_wordsA_526 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_wordsA_526 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_wordsA_526 v5 v6
du_wordsA_526 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsA_526 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe du_wordsA_526 (coe v7) (coe v5))
                       (coe du_wordsA_526 (coe v8) (coe v6))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Syntax.Step.regA
d_regA_532 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_440 -> Bool
d_regA_532 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_regA_532 v5
du_regA_532 :: T_Kind_440 -> Bool
du_regA_532 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         C_k'45'reg_442 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Step.pureW
d_pureW_534 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureW_534 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_pureW_534 v5
du_pureW_534 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureW_534 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_pureS_522
         (coe
            MAlonzo.Code.Once.SigOp.Info.du_effect_216
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_wordsA_526
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0))
            (coe
               MAlonzo.Code.Once.SigOp.Info.d_baseA_120
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
         (coe
            du_regA_532
            (coe
               du_kind_450
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))))
-- Once.LinCore.VCode.Syntax.Step.wAns
d_wAns_538 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_wAns_538 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_wAns_538 v1 v5 v6
du_wAns_538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_wAns_538 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rSigopVal_1216 (coe v0)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))
      (coe
         MAlonzo.Code.Once.SigOp.Info.du_effect_216
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
      (coe
         MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_decodeWs_1146
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_baseA_120
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe v2))
-- Once.LinCore.VCode.Syntax.Step.wordRun
d_wordRun_544 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordRun_544 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_wordRun_544 v1 v5 v6 v7
du_wordRun_544 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordRun_544 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe du_wAns_538 (coe v0) (coe v1) (coe v2))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.du_present_1054
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.du_decodeWs_1146
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
               (coe v2)))
         (coe v3)
         (coe
            C_mem_350
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                  (coe d_loc_346 (coe v3)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                  (coe d_loc_346 (coe v3)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                  (coe d_loc_346 (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                  (coe d_loc_346 (coe v3)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                  (coe d_loc_346 (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                  (coe d_loc_346 (coe v3))))
            (coe d_alloc_348 (coe v3))))
-- Once.LinCore.VCode.Syntax.Step.vopRun
d_vopRun_552 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_vopRun_552 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_vopRun_552 v1 v5 v6 v7 v8
du_vopRun_552 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_vopRun_552 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_pureW_534 (coe v1))
      (coe du_wordRun_544 (coe v0) (coe v1) (coe v2) (coe v4))
      (coe du_opRun_502 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Syntax.Step.nzRun
d_nzRun_562 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_nzRun_562 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_562 v1 v5 v6
du_nzRun_562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_nzRun_562 v0 v1 v2
  = let v3
          = coe
              C_mem_350
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                    (coe d_loc_346 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                    (coe d_loc_346 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                    (coe d_loc_346 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                    (coe d_loc_346 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                    (coe d_loc_346 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                    (coe d_loc_346 (coe v2))))
              (coe d_alloc_348 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_358 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_898))
                       (coe
                          du_withO_370
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Syntax.Step.zRun
d_zRun_572 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_zRun_572 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_zRun_572 v1 v5 v6
du_zRun_572 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_zRun_572 v0 v1 v2
  = coe
      du_run_358 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_900))
      (coe du_withO_370 (coe v1) (coe v2))
-- Once.LinCore.VCode.Syntax.Step.pushM
d_pushM_578 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_pushM_578 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_pushM_578 v1 v5 v6
du_pushM_578 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_pushM_578 v0 v1 v2
  = case coe v2 of
      C_mem_350 v3 v4
        -> coe
             C_mem_350
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_push'45'mem_2384 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1350 (coe v0)
                   (coe (1 :: Integer)) (coe v4))
                (coe v3))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'frame_1350 (coe v0)
                (coe (1 :: Integer)) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushIf
d_pushIf_586 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_pushIf_586 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushIf_586 v1 v5 v6 v7
du_pushIf_586 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_pushIf_586 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> if coe v4
             then coe v3
             else (case coe v2 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                       -> coe du_pushM_578 (coe v0) (coe v5) (coe v3)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            C_mem_350
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                                  (coe d_loc_346 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                                  (coe d_loc_346 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                                  (coe d_loc_346 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                                  (coe d_loc_346 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                                  (coe d_loc_346 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                                  (coe d_loc_346 (coe v3))))
                            (coe d_alloc_348 (coe v3))
                     _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             C_mem_350
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                   (coe d_loc_346 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                   (coe d_loc_346 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                   (coe d_loc_346 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                   (coe d_loc_346 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                   (coe d_loc_346 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                   (coe d_loc_346 (coe v3))))
             (coe d_alloc_348 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushzM
d_pushzM_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_pushzM_602 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushzM_602 v1 v5 v6 v7
du_pushzM_602 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_pushzM_602 v0 v1 v2 v3
  = coe
      du_pushIf_586 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1286
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.du_present_1054
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2794 (coe v0)
               (coe d_alloc_348 (coe v3)) (coe v1)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.du_sv'45'as'45'loc_2462
                  (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1236
               (coe d_loc_346 (coe v3)) (coe v1) (coe v2))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1236
         (coe d_loc_346 (coe v3)) (coe v1) (coe v2))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.popM
d_popM_612 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Mem_340 -> T_Mem_340
d_popM_612 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_popM_612 v5
du_popM_612 :: T_Mem_340 -> T_Mem_340
du_popM_612 v0
  = case coe v0 of
      C_mem_350 v1 v2
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   eqInt
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1624
                      (coe v2))
                   (coe (1 :: Integer)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_by'45'push_1368
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_saved'45'frames_1622
                      (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_marks_1634 (coe v2))))
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_pop'45'mem_2428
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 v1
                      (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1620
                         (coe v2))
                      (0 :: Integer))
                   v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1382
                   (coe v2)))
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v1))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v1)))
                (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.stepI
d_stepI_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_618 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_618 v1 v3 v4 v5 v6 v7
du_stepI_618 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_618 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_34 v6 v7
        -> coe
             du_use_398 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_296 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_42 v6 v7 v8
        -> coe
             du_use_398 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_388 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_358 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_368 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_50 v6 v7 v8
        -> coe
             du_use_398 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_398 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_358 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_370 (coe v10) (coe du_withI_368 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_58 v6 v7 v8
        -> coe
             du_use_398 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_388 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_358 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3746
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_368 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_64 v6 v7
        -> coe
             du_named_388 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7))
                (coe v5))
      C_vfree_70 v6 v7
        -> coe
             du_use_398 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_358 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780
                           (coe v7))
                        (coe du_withI_368 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_76 v6 v7 v8
        -> coe
             du_named_388 (coe v1) (coe v7) (coe v4)
             (coe du_run_358 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_82 v6 v7
        -> coe
             du_named_388 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3748 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_86 v6 v7
        -> coe
             du_named_388 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3756 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vop_94 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_sets_306 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_vopRun_552 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_vopRun_552 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_350
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                         (coe d_loc_346 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                         (coe d_loc_346 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                         (coe d_loc_346 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                         (coe d_loc_346 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                         (coe d_loc_346 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                         (coe d_loc_346 (coe v5))))
                   (coe d_alloc_348 (coe v5))))
             (coe du_gets_326 (coe v4) (coe v7))
      C_vnz_100 v6 v7
        -> coe
             du_use_398 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_388 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_562 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vz_106 v6 v7
        -> coe
             du_use_398 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_388 (coe v1) (coe v6) (coe v4)
                     (coe du_zRun_572 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_112 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_346 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                      (coe d_loc_346 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_346 (coe v5))))
                (coe d_alloc_348 (coe v5)))
      C_vcallc_122 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_346 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                      (coe d_loc_346 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_346 (coe v5))))
                (coe d_alloc_348 (coe v5)))
      C_vfreec_130 v6 v7 v8
        -> coe
             du_use_398 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_398 (coe v4) (coe v7) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_358 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784
                                   (coe v8) (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                                (coe
                                   du_withI_368 (coe v10) (coe du_withO_370 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vpush_134 v6
        -> coe
             du_use_398 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v7 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushM_578 (coe v0) (coe v7) (coe v5))))
             (coe
                (\ v7 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v7)))
      C_vpop_138 v6
        -> coe
             du_named_388 (coe v1) (coe v6) (coe v4) (coe du_popM_612 (coe v5))
      C_vpushz_144 v6 v7
        -> coe
             du_use_398 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushzM_602 (coe v0) (coe v7) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vtake_150 v6 v7
        -> coe
             du_named_388 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vgive_156 v6 v7
        -> coe
             du_use_398 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_358 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                        (coe du_withO_370 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vbump_162 v6 v7
        -> coe
             du_named_388 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vbumpt_168 v6 v7
        -> coe
             du_named_388 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vfits_170
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922))
                (coe v5))
      C_vroom_174 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                du_run_358 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 (coe v6)))
                (coe v5))
      C_vkeep_178 v6
        -> coe
             du_use_398 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v7 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushM_578 (coe v0) (coe v7) (coe v5))))
             (coe
                (\ v7 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v7)))
      C_vcallt_184 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_346 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_346 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                      (coe d_loc_346 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_346 (coe v5))))
                (coe d_alloc_348 (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine._.Env
d_Env_910 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> ()
d_Env_910 = erased
-- Once.LinCore.VCode.Syntax.Machine._.Kind
d_Kind_912 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.Mem
d_Mem_914 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.W
d_W_918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> ()
d_W_918 = erased
-- Once.LinCore.VCode.Syntax.Machine._.ansM
d_ansM_920 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_Kind_440 -> Integer -> T_Mem_340 -> T_Mem_340
d_ansM_920 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_920 v1
du_ansM_920 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_440 -> Integer -> T_Mem_340 -> T_Mem_340
du_ansM_920 v0 = coe du_ansM_468 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.ansOut
d_ansOut_922 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_Kind_440 ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_922 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_922 v1
du_ansOut_922 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_440 ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_922 v0 = coe du_ansOut_482 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.argM
d_argM_924 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_Kind_440 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
d_argM_924 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_924 v1
du_argM_924 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_440 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
du_argM_924 v0 = coe du_argM_452 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufIn
d_bufIn_926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
d_bufIn_926 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_926 v1
du_bufIn_926 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> T_Mem_340
du_bufIn_926 v0 = coe du_bufIn_410 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufOut
d_bufOut_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_928 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_928 v1
du_bufOut_928 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_928 v0 = coe du_bufOut_424 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.faultM
d_faultM_930 :: T_Mem_340 -> T_Mem_340
d_faultM_930 = coe d_faultM_352
-- Once.LinCore.VCode.Syntax.Machine._.gets
d_gets_932 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_932 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_932
du_gets_932 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_932 = coe du_gets_326
-- Once.LinCore.VCode.Syntax.Machine._.kind
d_kind_940 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_440
d_kind_940 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_940
du_kind_940 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_440
du_kind_940 v0 v1 = coe du_kind_450 v1
-- Once.LinCore.VCode.Syntax.Machine._.named
d_named_944 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_944 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_944 v3
du_named_944 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_944 v0 = coe du_named_388 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.nzRun
d_nzRun_946 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_nzRun_946 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_946 v1
du_nzRun_946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_nzRun_946 v0 = coe du_nzRun_562 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.opRun
d_opRun_948 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_948 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_948 v1
du_opRun_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_948 v0 = coe du_opRun_502 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.outOf
d_outOf_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_950 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_950
du_outOf_950 ::
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_950 = coe du_outOf_384
-- Once.LinCore.VCode.Syntax.Machine._.popM
d_popM_952 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> T_Mem_340 -> T_Mem_340
d_popM_952 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_popM_952
du_popM_952 :: T_Mem_340 -> T_Mem_340
du_popM_952 = coe du_popM_612
-- Once.LinCore.VCode.Syntax.Machine._.pureS
d_pureS_954 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
d_pureS_954 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_pureS_954
du_pureS_954 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureS_954 v0 v1 = coe du_pureS_522 v1
-- Once.LinCore.VCode.Syntax.Machine._.pureW
d_pureW_956 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
d_pureW_956 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_pureW_956
du_pureW_956 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureW_956 = coe du_pureW_534
-- Once.LinCore.VCode.Syntax.Machine._.pushIf
d_pushIf_958 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_pushIf_958 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushIf_958 v1
du_pushIf_958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_pushIf_958 v0 = coe du_pushIf_586 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushM
d_pushM_960 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_pushM_960 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushM_960 v1
du_pushM_960 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_pushM_960 v0 = coe du_pushM_578 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushzM
d_pushzM_962 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_pushzM_962 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushzM_962 v1
du_pushzM_962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_pushzM_962 v0 = coe du_pushzM_602 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.regA
d_regA_964 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> T_Kind_440 -> Bool
d_regA_964 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_regA_964
du_regA_964 :: T_Kind_440 -> Bool
du_regA_964 = coe du_regA_532
-- Once.LinCore.VCode.Syntax.Machine._.run
d_run_966 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_Mem_340 -> T_Mem_340
d_run_966 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_966 v1
du_run_966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_Mem_340 -> T_Mem_340
du_run_966 v0 = coe du_run_358 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.set
d_set_968 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_968 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_968 v3
du_set_968 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_968 v0 = coe du_set_296 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.sets
d_sets_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_970 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_970 v3
du_sets_970 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_970 v0 = coe du_sets_306 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.stepI
d_stepI_972 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_972 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_972 v1 v3 v4
du_stepI_972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_VIns_26 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_972 v0 v1 v2 = coe du_stepI_618 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Syntax.Machine._.use
d_use_974 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_340 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_340 -> AgdaAny) -> AgdaAny
d_use_974 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_974
du_use_974 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_340 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_340 -> AgdaAny) -> AgdaAny
du_use_974 v0 v1 v2 v3 v4 v5 = coe du_use_398 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Syntax.Machine._.vopRun
d_vopRun_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_vopRun_976 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_vopRun_976 v1
du_vopRun_976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_vopRun_976 v0 = coe du_vopRun_552 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.wAns
d_wAns_978 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_wAns_978 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_wAns_978 v1
du_wAns_978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_wAns_978 v0 = coe du_wAns_538 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.withI
d_withI_980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_withI_980 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_980
du_withI_980 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_withI_980 = coe du_withI_368
-- Once.LinCore.VCode.Syntax.Machine._.withO
d_withO_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_withO_982 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_982
du_withO_982 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_withO_982 = coe du_withO_370
-- Once.LinCore.VCode.Syntax.Machine._.wordRun
d_wordRun_984 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordRun_984 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_wordRun_984 v1
du_wordRun_984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_340 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordRun_984 v0 = coe du_wordRun_544 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.wordsA
d_wordsA_986 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_wordsA_986 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_wordsA_986
du_wordsA_986 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsA_986 = coe du_wordsA_526
-- Once.LinCore.VCode.Syntax.Machine._.zRun
d_zRun_988 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
d_zRun_988 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_zRun_988 v1
du_zRun_988 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_340 -> T_Mem_340
du_zRun_988 v0 = coe du_zRun_572 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.alloc
d_alloc_1000 ::
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_1000 v0 = coe d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.loc
d_loc_1002 ::
  T_Mem_340 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_1002 v0 = coe d_loc_346 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine.VProg
d_VProg_1020 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> ()
d_VProg_1020 = erased
-- Once.LinCore.VCode.Syntax.Machine.findFn
d_findFn_1022 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_228
d_findFn_1022 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_1022 v6 v7
du_findFn_1022 ::
  [T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_228
du_findFn_1022 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_244 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_1022 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.blockAt
d_blockAt_1032 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VBlock_212] -> Integer -> Maybe T_VBlock_212
d_blockAt_1032 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_blockAt_1032 v6 v7
du_blockAt_1032 :: [T_VBlock_212] -> Integer -> Maybe T_VBlock_212
du_blockAt_1032 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_1032 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp
d_Susp_1046 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_1046
  = C_susp_1068 Integer [T_VBlock_212]
                (AgdaAny ->
                 Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                T_VCode_188 [AgdaAny]
-- Once.LinCore.VCode.Syntax.Machine.Susp.sframe
d_sframe_1058 :: T_Susp_1046 -> Integer
d_sframe_1058 v0
  = case coe v0 of
      C_susp_1068 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sblocks
d_sblocks_1060 :: T_Susp_1046 -> [T_VBlock_212]
d_sblocks_1060 v0
  = case coe v0 of
      C_susp_1068 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.senv
d_senv_1062 ::
  T_Susp_1046 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_1062 v0
  = case coe v0 of
      C_susp_1068 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.scode
d_scode_1064 :: T_Susp_1046 -> T_VCode_188
d_scode_1064 v0
  = case coe v0 of
      C_susp_1068 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sres
d_sres_1066 :: T_Susp_1046 -> [AgdaAny]
d_sres_1066 v0
  = case coe v0 of
      C_susp_1068 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState
d_VState_1070 a0 a1 a2 a3 a4 a5 = ()
data T_VState_1070
  = C_vstate_1096 Integer [T_VBlock_212] T_VCode_188
                  (AgdaAny ->
                   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                  T_Mem_340 [T_Susp_1046]
-- Once.LinCore.VCode.Syntax.Machine.VState.frame
d_frame_1084 :: T_VState_1070 -> Integer
d_frame_1084 v0
  = case coe v0 of
      C_vstate_1096 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.blocks
d_blocks_1086 :: T_VState_1070 -> [T_VBlock_212]
d_blocks_1086 v0
  = case coe v0 of
      C_vstate_1096 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.code
d_code_1088 :: T_VState_1070 -> T_VCode_188
d_code_1088 v0
  = case coe v0 of
      C_vstate_1096 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.env
d_env_1090 ::
  T_VState_1070 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_1090 v0
  = case coe v0 of
      C_vstate_1096 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.vmem
d_vmem_1092 :: T_VState_1070 -> T_Mem_340
d_vmem_1092 v0
  = case coe v0 of
      C_vstate_1096 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.stack
d_stack_1094 :: T_VState_1070 -> [T_Susp_1046]
d_stack_1094 v0
  = case coe v0 of
      C_vstate_1096 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.∅
d_'8709'_1098 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_'8709'_1098 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_1098
du_'8709'_1098 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_1098 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Syntax.Machine.enterM
d_enterM_1100 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> Integer -> T_Mem_340 -> T_Mem_340
d_enterM_1100 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_enterM_1100 v1 v6 v7
du_enterM_1100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_340 -> T_Mem_340
du_enterM_1100 v0 v1 v2
  = case coe v2 of
      C_mem_350 v3 v4
        -> coe
             C_mem_350
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1770 (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v3))
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_138 v0
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_138 v0
                         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1620
                            (coe v4))
                         (1 :: Integer))
                      v1)
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_grow'45'frame_1858 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'call_1356 (coe v0)
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.leaveM
d_leaveM_1110 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> Integer -> T_Mem_340 -> T_Mem_340
d_leaveM_1110 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_1110 v6 v7
du_leaveM_1110 :: Integer -> T_Mem_340 -> T_Mem_340
du_leaveM_1110 v0 v1
  = case coe v1 of
      C_mem_350 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_by'45'call_1364
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_marks_1634 (coe v3)))
                (coe
                   eqInt (coe v0)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1624
                      (coe v3))))
             (coe
                C_mem_350 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1382
                   (coe v3)))
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v2)))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.faultS
d_faultS_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> T_VState_1070 -> T_VState_1070
d_faultS_1118 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_1118 v6
du_faultS_1118 :: T_VState_1070 -> T_VState_1070
du_faultS_1118 v0
  = coe
      C_vstate_1096 (coe d_frame_1084 (coe v0))
      (coe d_blocks_1086 (coe v0)) (coe d_code_1088 (coe v0))
      (coe d_env_1090 (coe v0))
      (coe
         C_mem_350
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
               (coe d_loc_346 (coe d_vmem_1092 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
               (coe d_loc_346 (coe d_vmem_1092 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
               (coe d_loc_346 (coe d_vmem_1092 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
               (coe d_loc_346 (coe d_vmem_1092 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
               (coe d_loc_346 (coe d_vmem_1092 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
               (coe d_loc_346 (coe d_vmem_1092 (coe v0)))))
         (coe d_alloc_348 (coe d_vmem_1092 (coe v0))))
      (coe d_stack_1094 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine.callS
d_callS_1122 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_VState_1070 ->
  Maybe T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_188 -> [AgdaAny] -> T_VState_1070
d_callS_1122 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_1122 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_1122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_228 -> Integer) ->
  T_VState_1070 ->
  Maybe T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_188 -> [AgdaAny] -> T_VState_1070
du_callS_1122 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_1096 (coe v2 v8) (coe d_blocks_252 (coe v8))
             (coe d_entry_250 (coe v8))
             (coe
                du_sets_306 (coe v1) (\ v9 -> coe du_'8709'_1098)
                (coe d_params_248 (coe v8)) (coe v5))
             (coe
                du_enterM_1100 (coe v0) (coe v2 v8) (coe d_vmem_1092 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_1068 (coe d_frame_1084 (coe v3))
                   (coe d_blocks_1086 (coe v3)) (coe d_env_1090 (coe v3)) (coe v6)
                   (coe v7))
                (coe d_stack_1094 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_1118 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.jumpS
d_jumpS_1142 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_VState_1070 -> Integer -> [AgdaAny] -> T_VState_1070
d_jumpS_1142 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_1142 v3 v6 v7 v8
du_jumpS_1142 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_1070 -> Integer -> [AgdaAny] -> T_VState_1070
du_jumpS_1142 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_1096 (coe d_frame_1084 (coe v1))
                (coe d_blocks_1086 (coe v1)) (coe d_body_222 (coe v4))
                (coe
                   du_sets_306 (coe v0) (coe d_env_1090 (coe v1))
                   (coe d_params_220 (coe v4)) (coe v5))
                (coe d_vmem_1092 (coe v1)) (coe d_stack_1094 (coe v1)))
           (coe du_faultS_1118 (coe v1))
           (coe du_gets_326 (coe d_env_1090 (coe v1)) (coe v3)))
      (coe du_faultS_1118 (coe v1))
      (coe du_blockAt_1032 (coe d_blocks_1086 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Syntax.Machine.retS
d_retS_1154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_VState_1070 ->
  [T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_1070
d_retS_1154 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_1154 v3 v6 v7 v8
du_retS_1154 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_1070 ->
  [T_Susp_1046] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_1070
du_retS_1154 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_1118 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_1068 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_1096 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_306 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_1110 (coe d_frame_1084 (coe v1))
                              (coe d_vmem_1092 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_1118 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.codeEntry
d_codeEntry_1190 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_Mem_340 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_1190 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_1190 v6
du_codeEntry_1190 ::
  T_Mem_340 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_1190 v0
  = coe du_codeOf_1198 (coe du_outOf_384 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine._.codeOf
d_codeOf_1198 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_1198 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_1198 v7
du_codeOf_1198 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_1198 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Machine.stepS
d_stepS_1202 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> T_VState_1070 -> T_VState_1070
d_stepS_1202 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_1202 v1 v3 v4 v5 v6 v7
du_stepS_1202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> T_VState_1070 -> T_VState_1070
du_stepS_1202 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
         (coe d_loc_346 (coe d_vmem_1092 (coe v5))))
      (coe v5)
      (coe
         du_go_1216 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_1088 (coe v5)))
-- Once.LinCore.VCode.Syntax.Machine._.e
d_e_1212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] ->
  T_VState_1070 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_1212 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_1212 v7
du_e_1212 ::
  T_VState_1070 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_1212 v0 = coe d_env_1090 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.m
d_m_1214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> T_VState_1070 -> T_Mem_340
d_m_1214 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_1214 v7
du_m_1214 :: T_VState_1070 -> T_Mem_340
du_m_1214 v0 = coe d_vmem_1092 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.go
d_go_1216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> T_VState_1070 -> T_VCode_188 -> T_VState_1070
d_go_1216 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_1216 v1 v3 v4 v5 v6 v7 v8
du_go_1216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> T_VState_1070 -> T_VCode_188 -> T_VState_1070
du_go_1216 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__192 v7 v8
        -> let v9
                 = coe
                     C_vstate_1096 (coe d_frame_1084 (coe v5))
                     (coe d_blocks_1086 (coe v5)) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_618 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1212 (coe v5)) (coe du_m_1214 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_618 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1212 (coe v5)) (coe du_m_1214 (coe v5))))
                     (coe d_stack_1094 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_112 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_1122 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_1022 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_1118 (coe v5))
                       (coe du_gets_326 (coe du_e_1212 (coe v5)) (coe v11))
                C_vcallc_122 v10 v11 v12 v13
                  -> coe
                       du_use_398 (coe du_e_1212 (coe v5)) (coe v10)
                       (coe du_m_1214 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_1122 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_1096 (coe d_frame_1084 (coe v5))
                                            (coe d_blocks_1086 (coe v5)) (coe d_code_1088 (coe v5))
                                            (coe d_env_1090 (coe v5))
                                            (coe
                                               du_run_358 (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                                                     (coe
                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                        (coe v11)))
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                               (coe
                                                  du_withI_368 (coe v14) (coe du_m_1214 (coe v5))))
                                            (coe d_stack_1094 (coe v5)))
                                         (coe du_findFn_1022 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_1118 (coe v5))
                                    (coe
                                       du_codeEntry_1190
                                       (coe
                                          du_run_358 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                   (coe v11)))
                                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                          (coe du_withI_368 (coe v14) (coe du_m_1214 (coe v5))))))
                               (coe du_faultS_1118 (coe v5))
                               (coe du_gets_326 (coe du_e_1212 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_1096 (coe d_frame_1084 (coe v5))
                               (coe d_blocks_1086 (coe v5)) (coe d_code_1088 (coe v5))
                               (coe d_env_1090 (coe v5)) (coe v14) (coe d_stack_1094 (coe v5))))
                C_vcallt_184 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_1122 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_1022 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_1118 (coe v5))
                       (coe du_gets_326 (coe du_e_1212 (coe v5)) (coe v11))
                _ -> coe v9)
      C_jmp_196 v7 v8
        -> coe du_jumpS_1142 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_204 v7 v8 v9 v10 v11
        -> coe
             du_use_398 (coe du_e_1212 (coe v5)) (coe v7)
             (coe du_m_1214 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_1142 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_1142 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_1118 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_1096 (coe d_frame_1084 (coe v5))
                     (coe d_blocks_1086 (coe v5)) (coe d_code_1088 (coe v5))
                     (coe d_env_1090 (coe v5)) (coe v12) (coe d_stack_1094 (coe v5))))
      C_ret_206 v7
        -> coe
             du_retS_1154 (coe v1) (coe v5) (coe d_stack_1094 (coe v5))
             (coe du_gets_326 (coe du_e_1212 (coe v5)) (coe v7))
      C_leave_208
        -> coe
             C_vstate_1096 (coe d_frame_1084 (coe v5))
             (coe d_blocks_1086 (coe v5)) (coe d_code_1088 (coe v5))
             (coe d_env_1090 (coe v5))
             (coe
                C_mem_350
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_346 (coe du_m_1214 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_346 (coe du_m_1214 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_346 (coe du_m_1214 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_346 (coe du_m_1214 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130
                      (coe d_loc_346 (coe du_m_1214 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_346 (coe du_m_1214 (coe v5)))))
                (coe d_alloc_348 (coe du_m_1214 (coe v5))))
             (coe d_stack_1094 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.stepsS
d_stepsS_1286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> Integer -> T_VState_1070 -> T_VState_1070
d_stepsS_1286 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_1286 v1 v3 v4 v5 v6 v7 v8
du_stepsS_1286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> Integer -> T_VState_1070 -> T_VState_1070
du_stepsS_1286 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_1286 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7)
                (coe
                   du_stepS_1202 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
