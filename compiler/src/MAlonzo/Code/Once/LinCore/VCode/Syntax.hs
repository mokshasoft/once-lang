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
  = C_vfun'8242'_260 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
                     [AgdaAny] T_VCode_188 [T_VBlock_212] Integer [Integer]
-- Once.LinCore.VCode.Syntax.VFun.name
d_name_246 ::
  T_VFun_228 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_246 v0
  = case coe v0 of
      C_vfun'8242'_260 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.frame
d_frame_248 :: T_VFun_228 -> Integer
d_frame_248 v0
  = case coe v0 of
      C_vfun'8242'_260 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.params
d_params_250 :: T_VFun_228 -> [AgdaAny]
d_params_250 v0
  = case coe v0 of
      C_vfun'8242'_260 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.entry
d_entry_252 :: T_VFun_228 -> T_VCode_188
d_entry_252 v0
  = case coe v0 of
      C_vfun'8242'_260 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.blocks
d_blocks_254 :: T_VFun_228 -> [T_VBlock_212]
d_blocks_254 v0
  = case coe v0 of
      C_vfun'8242'_260 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.retw
d_retw_256 :: T_VFun_228 -> Integer
d_retw_256 v0
  = case coe v0 of
      C_vfun'8242'_260 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.VFun.arms
d_arms_258 :: T_VFun_228 -> [Integer]
d_arms_258 v0
  = case coe v0 of
      C_vfun'8242'_260 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.W
d_W_310 ::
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
d_W_310 = erased
-- Once.LinCore.VCode.Syntax.Step.Env
d_Env_312 ::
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
d_Env_312 = erased
-- Once.LinCore.VCode.Syntax.Step.set
d_set_314 ::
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
d_set_314 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_314 v3 v5 v6 v7 v8
du_set_314 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_314 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Syntax.Step.sets
d_sets_324 ::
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
d_sets_324 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_324 v3 v5 v6 v7
du_sets_324 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_324 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_324 (coe v0)
                    (coe du_set_314 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.gets
d_gets_344 ::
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
d_gets_344 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_344 v5 v6
du_gets_344 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_344 v0 v1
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
                  (coe du_gets_344 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem
d_Mem_358 a0 a1 a2 a3 a4 = ()
data T_Mem_358
  = C_mem_368 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
-- Once.LinCore.VCode.Syntax.Step.Mem.loc
d_loc_364 ::
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_364 v0
  = case coe v0 of
      C_mem_368 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.Mem.alloc
d_alloc_366 ::
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_366 v0
  = case coe v0 of
      C_mem_368 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.faultM
d_faultM_370 :: T_Mem_358 -> T_Mem_358
d_faultM_370 v0
  = case coe v0 of
      C_mem_368 v1 v2
        -> coe
             C_mem_368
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
d_run_376 ::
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
  T_Mem_358 -> T_Mem_358
d_run_376 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_376 v1 v5 v6
du_run_376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_Mem_358 -> T_Mem_358
du_run_376 v0 v1 v2
  = case coe v2 of
      C_mem_368 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1246 (coe v0)
                (coe v1) (coe v3) (coe v4))
             (coe
                C_mem_368
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7076
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_7076
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_368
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
d_withI_386 ::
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
  T_Mem_358 -> T_Mem_358
d_withI_386 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_386 v5 v6
du_withI_386 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_withI_386 v0 v1
  = case coe v1 of
      C_mem_368 v2 v3
        -> coe
             C_mem_368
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
d_withO_388 ::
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
  T_Mem_358 -> T_Mem_358
d_withO_388 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_388 v5 v6
du_withO_388 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_withO_388 v0 v1
  = case coe v1 of
      C_mem_368 v2 v3
        -> coe
             C_mem_368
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
d_outOf_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_402 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_402 v5
du_outOf_402 ::
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_402 v0
  = case coe v0 of
      C_mem_368 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.named
d_named_406 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_406 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_406 v3 v5 v6 v7
du_named_406 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_406 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_314 (coe v0) (coe v2) (coe v1) (coe du_outOf_402 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.use
d_use_416 ::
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
  T_Mem_358 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_358 -> AgdaAny) -> AgdaAny
d_use_416 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_416 v6 v7 v8 v9 v10
du_use_416 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_358 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_358 -> AgdaAny) -> AgdaAny
du_use_416 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_368
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                  (coe d_loc_364 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                  (coe d_loc_364 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                  (coe d_loc_364 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                  (coe d_loc_364 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                  (coe d_loc_364 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                  (coe d_loc_364 (coe v2))))
            (coe d_alloc_366 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Syntax.Step.bufIn
d_bufIn_428 ::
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
  T_Mem_358 -> T_Mem_358
d_bufIn_428 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_428 v1 v5 v6 v7
du_bufIn_428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> T_Mem_358
du_bufIn_428 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_428 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732 (coe v1)))
                (coe du_withO_388 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.bufOut
d_bufOut_442 ::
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
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_442 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_442 v1 v5 v6 v7
du_bufOut_442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_442 v0 v1 v2 v3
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
                      du_outOf_402
                      (coe
                         du_run_376 (coe v0)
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
                         du_bufOut_442 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_376 (coe v0)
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
                      du_bufOut_442 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_376 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3732 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Syntax.Step.Kind
d_Kind_458 a0 a1 a2 a3 a4 = ()
data T_Kind_458 = C_k'45'reg_460 | C_k'45'mem_462 | C_k'45'none_464
-- Once.LinCore.VCode.Syntax.Step.kind
d_kind_468 ::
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
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_458
d_kind_468 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_468 v6
du_kind_468 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_458
du_kind_468 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_464
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_464
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_460
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_460
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_462
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_462
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.argM
d_argM_470 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_458 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> T_Mem_358
d_argM_470 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_470 v1 v5 v6 v7
du_argM_470 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_458 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> T_Mem_358
du_argM_470 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_460
        -> case coe v2 of
             []
               -> coe
                    C_mem_368
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                          (coe d_loc_364 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                          (coe d_loc_364 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                          (coe d_loc_364 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                          (coe d_loc_364 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                          (coe d_loc_364 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                          (coe d_loc_364 (coe v3))))
                    (coe d_alloc_366 (coe v3))
             (:) v4 v5 -> coe du_withI_386 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_462
        -> coe
             du_run_376 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3744
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_464
        -> coe
             du_run_376 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3744
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansM
d_ansM_486 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_458 -> Integer -> T_Mem_358 -> T_Mem_358
d_ansM_486 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_486 v1 v5 v6 v7
du_ansM_486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_458 -> Integer -> T_Mem_358 -> T_Mem_358
du_ansM_486 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_460 -> coe v3
      C_k'45'mem_462
        -> coe
             du_run_376 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3744
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_464 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.ansOut
d_ansOut_500 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_458 ->
  Integer ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_500 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_500 v1 v5 v6 v7 v8
du_ansOut_500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_458 ->
  Integer ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_500 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_460
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_402 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_462
        -> coe du_bufOut_442 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_464
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.opRun
d_opRun_520 ::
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
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_520 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_520 v1 v5 v6 v7 v8
du_opRun_520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_520 v0 v1 v2 v3 v4
  = coe
      du_ansOut_500 (coe v0)
      (coe
         du_kind_468
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_376 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3770
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1)))
         (coe
            du_ansM_486 (coe v0)
            (coe
               du_kind_468
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_470 (coe v0)
               (coe
                  du_kind_468
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_428 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Syntax.Step.pureS
d_pureS_540 ::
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
d_pureS_540 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_pureS_540 v6
du_pureS_540 ::
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureS_540 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Step.wordsA
d_wordsA_544 ::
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
d_wordsA_544 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_wordsA_544 v5 v6
du_wordsA_544 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsA_544 v0 v1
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
                       (coe du_wordsA_544 (coe v7) (coe v5))
                       (coe du_wordsA_544 (coe v8) (coe v6))
                _ -> coe v2
         _ -> coe v2)
-- Once.LinCore.VCode.Syntax.Step.regA
d_regA_550 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Kind_458 -> Bool
d_regA_550 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_regA_550 v5
du_regA_550 :: T_Kind_458 -> Bool
du_regA_550 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         C_k'45'reg_460 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Step.pureW
d_pureW_552 ::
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
d_pureW_552 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_pureW_552 v5
du_pureW_552 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureW_552 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         du_pureS_540
         (coe
            MAlonzo.Code.Once.SigOp.Info.du_effect_216
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            du_wordsA_544
            (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0))
            (coe
               MAlonzo.Code.Once.SigOp.Info.d_baseA_120
               (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))
         (coe
            du_regA_550
            (coe
               du_kind_468
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0))))))
-- Once.LinCore.VCode.Syntax.Step.wAns
d_wAns_556 ::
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
d_wAns_556 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_wAns_556 v1 v5 v6
du_wAns_556 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_wAns_556 v0 v1 v2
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
d_wordRun_562 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordRun_562 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_wordRun_562 v1 v5 v6 v7
du_wordRun_562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordRun_562 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe du_wAns_556 (coe v0) (coe v1) (coe v2))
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
            C_mem_368
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                  (coe d_loc_364 (coe v3)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                  (coe d_loc_364 (coe v3)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                  (coe d_loc_364 (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                  (coe d_loc_364 (coe v3)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                  (coe d_loc_364 (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                  (coe d_loc_364 (coe v3))))
            (coe d_alloc_366 (coe v3))))
-- Once.LinCore.VCode.Syntax.Step.vopRun
d_vopRun_570 ::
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
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_vopRun_570 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_vopRun_570 v1 v5 v6 v7 v8
du_vopRun_570 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_vopRun_570 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe du_pureW_552 (coe v1))
      (coe du_wordRun_562 (coe v0) (coe v1) (coe v2) (coe v4))
      (coe du_opRun_520 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
-- Once.LinCore.VCode.Syntax.Step.nzRun
d_nzRun_580 ::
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
  T_Mem_358 -> T_Mem_358
d_nzRun_580 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_580 v1 v5 v6
du_nzRun_580 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_nzRun_580 v0 v1 v2
  = let v3
          = coe
              C_mem_368
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                    (coe d_loc_364 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                    (coe d_loc_364 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                    (coe d_loc_364 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                    (coe d_loc_364 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                    (coe d_loc_364 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                    (coe d_loc_364 (coe v2))))
              (coe d_alloc_366 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_376 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_898))
                       (coe
                          du_withO_388
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Syntax.Step.zRun
d_zRun_590 ::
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
  T_Mem_358 -> T_Mem_358
d_zRun_590 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_zRun_590 v1 v5 v6
du_zRun_590 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_zRun_590 v0 v1 v2
  = coe
      du_run_376 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_900))
      (coe du_withO_388 (coe v1) (coe v2))
-- Once.LinCore.VCode.Syntax.Step.pushM
d_pushM_596 ::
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
  T_Mem_358 -> T_Mem_358
d_pushM_596 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_pushM_596 v1 v5 v6
du_pushM_596 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_pushM_596 v0 v1 v2
  = case coe v2 of
      C_mem_368 v3 v4
        -> coe
             C_mem_368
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
d_pushIf_604 ::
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
  T_Mem_358 -> T_Mem_358
d_pushIf_604 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushIf_604 v1 v5 v6 v7
du_pushIf_604 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_pushIf_604 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> if coe v4
             then coe v3
             else (case coe v2 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
                       -> coe du_pushM_596 (coe v0) (coe v5) (coe v3)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            C_mem_368
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                                  (coe d_loc_364 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                                  (coe d_loc_364 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                                  (coe d_loc_364 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                                  (coe d_loc_364 (coe v3)))
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                                  (coe d_loc_364 (coe v3)))
                               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                                  (coe d_loc_364 (coe v3))))
                            (coe d_alloc_366 (coe v3))
                     _ -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             C_mem_368
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                   (coe d_loc_364 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                   (coe d_loc_364 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                   (coe d_loc_364 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                   (coe d_loc_364 (coe v3)))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                   (coe d_loc_364 (coe v3)))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                   (coe d_loc_364 (coe v3))))
             (coe d_alloc_366 (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Step.pushzM
d_pushzM_620 ::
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
  T_Mem_358 -> T_Mem_358
d_pushzM_620 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_pushzM_620 v1 v5 v6 v7
du_pushzM_620 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_pushzM_620 v0 v1 v2 v3
  = coe
      du_pushIf_604 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_ifRd_1286
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.du_present_1054
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2794 (coe v0)
               (coe d_alloc_366 (coe v3)) (coe v1)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.du_sv'45'as'45'loc_2462
                  (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1236
               (coe d_loc_364 (coe v3)) (coe v1) (coe v2))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_atWord_1236
         (coe d_loc_364 (coe v3)) (coe v1) (coe v2))
      (coe v3)
-- Once.LinCore.VCode.Syntax.Step.popM
d_popM_630 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  T_Mem_358 -> T_Mem_358
d_popM_630 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_popM_630 v5
du_popM_630 :: T_Mem_358 -> T_Mem_358
du_popM_630 v0
  = case coe v0 of
      C_mem_368 v1 v2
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
                C_mem_368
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
                C_mem_368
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
d_stepI_636 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_636 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_636 v1 v3 v4 v5 v6 v7
du_stepI_636 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_636 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_34 v6 v7
        -> coe
             du_use_416 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_314 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_42 v6 v7 v8
        -> coe
             du_use_416 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_406 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_376 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_386 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_50 v6 v7 v8
        -> coe
             du_use_416 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_416 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_376 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_388 (coe v10) (coe du_withI_386 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_58 v6 v7 v8
        -> coe
             du_use_416 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_406 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_376 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3746
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_386 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_64 v6 v7
        -> coe
             du_named_406 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7))
                (coe v5))
      C_vfree_70 v6 v7
        -> coe
             du_use_416 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_376 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3780
                           (coe v7))
                        (coe du_withI_386 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_76 v6 v7 v8
        -> coe
             du_named_406 (coe v1) (coe v7) (coe v4)
             (coe du_run_376 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_82 v6 v7
        -> coe
             du_named_406 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3748 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_86 v6 v7
        -> coe
             du_named_406 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_376 (coe v0)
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
                     du_sets_324 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_vopRun_570 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_vopRun_570 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_368
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                         (coe d_loc_364 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                         (coe d_loc_364 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                         (coe d_loc_364 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                         (coe d_loc_364 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                         (coe d_loc_364 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                         (coe d_loc_364 (coe v5))))
                   (coe d_alloc_366 (coe v5))))
             (coe du_gets_344 (coe v4) (coe v7))
      C_vnz_100 v6 v7
        -> coe
             du_use_416 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_406 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_580 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vz_106 v6 v7
        -> coe
             du_use_416 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_406 (coe v1) (coe v6) (coe v4)
                     (coe du_zRun_590 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_112 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_368
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_364 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                      (coe d_loc_364 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_364 (coe v5))))
                (coe d_alloc_366 (coe v5)))
      C_vcallc_122 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_368
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_364 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                      (coe d_loc_364 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_364 (coe v5))))
                (coe d_alloc_366 (coe v5)))
      C_vfreec_130 v6 v7 v8
        -> coe
             du_use_416 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_416 (coe v4) (coe v7) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_376 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3784
                                   (coe v8) (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
                                (coe
                                   du_withI_386 (coe v10) (coe du_withO_388 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vpush_134 v6
        -> coe
             du_use_416 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v7 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushM_596 (coe v0) (coe v7) (coe v5))))
             (coe
                (\ v7 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v7)))
      C_vpop_138 v6
        -> coe
             du_named_406 (coe v1) (coe v6) (coe v4) (coe du_popM_630 (coe v5))
      C_vpushz_144 v6 v7
        -> coe
             du_use_416 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushzM_620 (coe v0) (coe v7) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vtake_150 v6 v7
        -> coe
             du_named_406 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'take_914
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vgive_156 v6 v7
        -> coe
             du_use_416 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_376 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'give_916
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                        (coe du_withO_388 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vbump_162 v6 v7
        -> coe
             du_named_406 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bump_918
                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) (coe v7)))
                (coe v5))
      C_vbumpt_168 v6 v7
        -> coe
             du_named_406 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_376 (coe v0)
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
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922))
                (coe v5))
      C_vroom_174 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                du_run_376 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 (coe v6)))
                (coe v5))
      C_vkeep_178 v6
        -> coe
             du_use_416 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v7 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe du_pushM_596 (coe v0) (coe v7) (coe v5))))
             (coe
                (\ v7 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v7)))
      C_vcallt_184 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_368
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_364 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_364 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
                      (coe d_loc_364 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_364 (coe v5))))
                (coe d_alloc_366 (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine._.Env
d_Env_928 ::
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
d_Env_928 = erased
-- Once.LinCore.VCode.Syntax.Machine._.Kind
d_Kind_930 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.Mem
d_Mem_932 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Syntax.Machine._.W
d_W_936 ::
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
d_W_936 = erased
-- Once.LinCore.VCode.Syntax.Machine._.ansM
d_ansM_938 ::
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
  T_Kind_458 -> Integer -> T_Mem_358 -> T_Mem_358
d_ansM_938 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_938 v1
du_ansM_938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_458 -> Integer -> T_Mem_358 -> T_Mem_358
du_ansM_938 v0 = coe du_ansM_486 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.ansOut
d_ansOut_940 ::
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
  T_Kind_458 ->
  Integer ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_940 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_940 v1
du_ansOut_940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_458 ->
  Integer ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_940 v0 = coe du_ansOut_500 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.argM
d_argM_942 ::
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
  T_Kind_458 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> T_Mem_358
d_argM_942 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_942 v1
du_argM_942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_458 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> T_Mem_358
du_argM_942 v0 = coe du_argM_470 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufIn
d_bufIn_944 ::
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
  T_Mem_358 -> T_Mem_358
d_bufIn_944 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_944 v1
du_bufIn_944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> T_Mem_358
du_bufIn_944 v0 = coe du_bufIn_428 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.bufOut
d_bufOut_946 ::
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
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_946 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_946 v1
du_bufOut_946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_946 v0 = coe du_bufOut_442 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.faultM
d_faultM_948 :: T_Mem_358 -> T_Mem_358
d_faultM_948 = coe d_faultM_370
-- Once.LinCore.VCode.Syntax.Machine._.gets
d_gets_950 ::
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
d_gets_950 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_950
du_gets_950 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_950 = coe du_gets_344
-- Once.LinCore.VCode.Syntax.Machine._.kind
d_kind_958 ::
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
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_458
d_kind_958 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_958
du_kind_958 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_458
du_kind_958 v0 v1 = coe du_kind_468 v1
-- Once.LinCore.VCode.Syntax.Machine._.named
d_named_962 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_962 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_962 v3
du_named_962 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_962 v0 = coe du_named_406 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.nzRun
d_nzRun_964 ::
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
  T_Mem_358 -> T_Mem_358
d_nzRun_964 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_964 v1
du_nzRun_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_nzRun_964 v0 = coe du_nzRun_580 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.opRun
d_opRun_966 ::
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
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_966 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_966 v1
du_opRun_966 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_966 v0 = coe du_opRun_520 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.outOf
d_outOf_968 ::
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
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_968 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_968
du_outOf_968 ::
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_968 = coe du_outOf_402
-- Once.LinCore.VCode.Syntax.Machine._.popM
d_popM_970 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> T_Mem_358 -> T_Mem_358
d_popM_970 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_popM_970
du_popM_970 :: T_Mem_358 -> T_Mem_358
du_popM_970 = coe du_popM_630
-- Once.LinCore.VCode.Syntax.Machine._.pureS
d_pureS_972 ::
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
d_pureS_972 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_pureS_972
du_pureS_972 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 -> Bool
du_pureS_972 v0 v1 = coe du_pureS_540 v1
-- Once.LinCore.VCode.Syntax.Machine._.pureW
d_pureW_974 ::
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
d_pureW_974 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_pureW_974
du_pureW_974 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 -> Bool
du_pureW_974 = coe du_pureW_552
-- Once.LinCore.VCode.Syntax.Machine._.pushIf
d_pushIf_976 ::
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
  T_Mem_358 -> T_Mem_358
d_pushIf_976 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushIf_976 v1
du_pushIf_976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_pushIf_976 v0 = coe du_pushIf_604 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushM
d_pushM_978 ::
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
  T_Mem_358 -> T_Mem_358
d_pushM_978 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushM_978 v1
du_pushM_978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_pushM_978 v0 = coe du_pushM_596 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.pushzM
d_pushzM_980 ::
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
  T_Mem_358 -> T_Mem_358
d_pushzM_980 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_pushzM_980 v1
du_pushzM_980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_pushzM_980 v0 = coe du_pushzM_620 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.regA
d_regA_982 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> T_Kind_458 -> Bool
d_regA_982 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_regA_982
du_regA_982 :: T_Kind_458 -> Bool
du_regA_982 = coe du_regA_550
-- Once.LinCore.VCode.Syntax.Machine._.run
d_run_984 ::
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
  T_Mem_358 -> T_Mem_358
d_run_984 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_984 v1
du_run_984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  T_Mem_358 -> T_Mem_358
du_run_984 v0 = coe du_run_376 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.set
d_set_986 ::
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
d_set_986 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_986 v3
du_set_986 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_986 v0 = coe du_set_314 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.sets
d_sets_988 ::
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
d_sets_988 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_988 v3
du_sets_988 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_988 v0 = coe du_sets_324 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.stepI
d_stepI_990 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_990 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_990 v1 v3 v4
du_stepI_990 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_990 v0 v1 v2 = coe du_stepI_636 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Syntax.Machine._.use
d_use_992 ::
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
  T_Mem_358 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_358 -> AgdaAny) -> AgdaAny
d_use_992 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_992
du_use_992 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_358 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_358 -> AgdaAny) -> AgdaAny
du_use_992 v0 v1 v2 v3 v4 v5 = coe du_use_416 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Syntax.Machine._.vopRun
d_vopRun_994 ::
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
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_vopRun_994 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_vopRun_994 v1
du_vopRun_994 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_vopRun_994 v0 = coe du_vopRun_570 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.wAns
d_wAns_996 ::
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
d_wAns_996 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_wAns_996 v1
du_wAns_996 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_wAns_996 v0 = coe du_wAns_556 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.withI
d_withI_998 ::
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
  T_Mem_358 -> T_Mem_358
d_withI_998 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_998
du_withI_998 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_withI_998 = coe du_withI_386
-- Once.LinCore.VCode.Syntax.Machine._.withO
d_withO_1000 ::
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
  T_Mem_358 -> T_Mem_358
d_withO_1000 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_1000
du_withO_1000 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_withO_1000 = coe du_withO_388
-- Once.LinCore.VCode.Syntax.Machine._.wordRun
d_wordRun_1002 ::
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
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_wordRun_1002 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_wordRun_1002 v1
du_wordRun_1002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_358 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_wordRun_1002 v0 = coe du_wordRun_562 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.wordsA
d_wordsA_1004 ::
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
d_wordsA_1004 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_wordsA_1004
du_wordsA_1004 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_wordsA_1004 = coe du_wordsA_544
-- Once.LinCore.VCode.Syntax.Machine._.zRun
d_zRun_1006 ::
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
  T_Mem_358 -> T_Mem_358
d_zRun_1006 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_zRun_1006 v1
du_zRun_1006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_358 -> T_Mem_358
du_zRun_1006 v0 = coe du_zRun_590 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.alloc
d_alloc_1018 ::
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_alloc_1018 v0 = coe d_alloc_366 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.Mem.loc
d_loc_1020 ::
  T_Mem_358 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_loc_1020 v0 = coe d_loc_364 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine.VProg
d_VProg_1038 ::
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
d_VProg_1038 = erased
-- Once.LinCore.VCode.Syntax.Machine.findFn
d_findFn_1040 ::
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
d_findFn_1040 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_1040 v6 v7
du_findFn_1040 ::
  [T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_228
du_findFn_1040 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_246 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_1040 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.blockAt
d_blockAt_1050 ::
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
d_blockAt_1050 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_blockAt_1050 v6 v7
du_blockAt_1050 :: [T_VBlock_212] -> Integer -> Maybe T_VBlock_212
du_blockAt_1050 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_1050 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp
d_Susp_1064 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_1064
  = C_susp_1086 Integer [T_VBlock_212]
                (AgdaAny ->
                 Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                T_VCode_188 [AgdaAny]
-- Once.LinCore.VCode.Syntax.Machine.Susp.sframe
d_sframe_1076 :: T_Susp_1064 -> Integer
d_sframe_1076 v0
  = case coe v0 of
      C_susp_1086 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sblocks
d_sblocks_1078 :: T_Susp_1064 -> [T_VBlock_212]
d_sblocks_1078 v0
  = case coe v0 of
      C_susp_1086 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.senv
d_senv_1080 ::
  T_Susp_1064 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_1080 v0
  = case coe v0 of
      C_susp_1086 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.scode
d_scode_1082 :: T_Susp_1064 -> T_VCode_188
d_scode_1082 v0
  = case coe v0 of
      C_susp_1086 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.Susp.sres
d_sres_1084 :: T_Susp_1064 -> [AgdaAny]
d_sres_1084 v0
  = case coe v0 of
      C_susp_1086 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState
d_VState_1088 a0 a1 a2 a3 a4 a5 = ()
data T_VState_1088
  = C_vstate_1114 Integer [T_VBlock_212] T_VCode_188
                  (AgdaAny ->
                   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                  T_Mem_358 [T_Susp_1064]
-- Once.LinCore.VCode.Syntax.Machine.VState.frame
d_frame_1102 :: T_VState_1088 -> Integer
d_frame_1102 v0
  = case coe v0 of
      C_vstate_1114 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.blocks
d_blocks_1104 :: T_VState_1088 -> [T_VBlock_212]
d_blocks_1104 v0
  = case coe v0 of
      C_vstate_1114 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.code
d_code_1106 :: T_VState_1088 -> T_VCode_188
d_code_1106 v0
  = case coe v0 of
      C_vstate_1114 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.env
d_env_1108 ::
  T_VState_1088 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_1108 v0
  = case coe v0 of
      C_vstate_1114 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.vmem
d_vmem_1110 :: T_VState_1088 -> T_Mem_358
d_vmem_1110 v0
  = case coe v0 of
      C_vstate_1114 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.VState.stack
d_stack_1112 :: T_VState_1088 -> [T_Susp_1064]
d_stack_1112 v0
  = case coe v0 of
      C_vstate_1114 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.∅
d_'8709'_1116 ::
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
d_'8709'_1116 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_1116
du_'8709'_1116 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_1116 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Syntax.Machine.enterM
d_enterM_1118 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> Integer -> T_Mem_358 -> T_Mem_358
d_enterM_1118 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7
  = du_enterM_1118 v1 v6 v7
du_enterM_1118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_358 -> T_Mem_358
du_enterM_1118 v0 v1 v2
  = case coe v2 of
      C_mem_368 v3 v4
        -> coe
             C_mem_368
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
d_leaveM_1128 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> Integer -> T_Mem_358 -> T_Mem_358
d_leaveM_1128 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_1128 v6 v7
du_leaveM_1128 :: Integer -> T_Mem_358 -> T_Mem_358
du_leaveM_1128 v0 v1
  = case coe v1 of
      C_mem_368 v2 v3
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
                C_mem_368 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1382
                   (coe v3)))
             (coe
                C_mem_368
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
d_faultS_1136 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) -> T_VState_1088 -> T_VState_1088
d_faultS_1136 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_1136 v6
du_faultS_1136 :: T_VState_1088 -> T_VState_1088
du_faultS_1136 v0
  = coe
      C_vstate_1114 (coe d_frame_1102 (coe v0))
      (coe d_blocks_1104 (coe v0)) (coe d_code_1106 (coe v0))
      (coe d_env_1108 (coe v0))
      (coe
         C_mem_368
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
               (coe d_loc_364 (coe d_vmem_1110 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
               (coe d_loc_364 (coe d_vmem_1110 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
               (coe d_loc_364 (coe d_vmem_1110 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
               (coe d_loc_364 (coe d_vmem_1110 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128
               (coe d_loc_364 (coe d_vmem_1110 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
               (coe d_loc_364 (coe d_vmem_1110 (coe v0)))))
         (coe d_alloc_366 (coe d_vmem_1110 (coe v0))))
      (coe d_stack_1112 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine.callS
d_callS_1140 ::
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
  T_VState_1088 ->
  Maybe T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_188 -> [AgdaAny] -> T_VState_1088
d_callS_1140 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_1140 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_1140 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_228 -> Integer) ->
  T_VState_1088 ->
  Maybe T_VFun_228 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_188 -> [AgdaAny] -> T_VState_1088
du_callS_1140 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_1114 (coe v2 v8) (coe d_blocks_254 (coe v8))
             (coe d_entry_252 (coe v8))
             (coe
                du_sets_324 (coe v1) (\ v9 -> coe du_'8709'_1116)
                (coe d_params_250 (coe v8)) (coe v5))
             (coe
                du_enterM_1118 (coe v0) (coe v2 v8) (coe d_vmem_1110 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_1086 (coe d_frame_1102 (coe v3))
                   (coe d_blocks_1104 (coe v3)) (coe d_env_1108 (coe v3)) (coe v6)
                   (coe v7))
                (coe d_stack_1112 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_1136 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.jumpS
d_jumpS_1160 ::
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
  T_VState_1088 -> Integer -> [AgdaAny] -> T_VState_1088
d_jumpS_1160 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_1160 v3 v6 v7 v8
du_jumpS_1160 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_1088 -> Integer -> [AgdaAny] -> T_VState_1088
du_jumpS_1160 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_1114 (coe d_frame_1102 (coe v1))
                (coe d_blocks_1104 (coe v1)) (coe d_body_222 (coe v4))
                (coe
                   du_sets_324 (coe v0) (coe d_env_1108 (coe v1))
                   (coe d_params_220 (coe v4)) (coe v5))
                (coe d_vmem_1110 (coe v1)) (coe d_stack_1112 (coe v1)))
           (coe du_faultS_1136 (coe v1))
           (coe du_gets_344 (coe d_env_1108 (coe v1)) (coe v3)))
      (coe du_faultS_1136 (coe v1))
      (coe du_blockAt_1050 (coe d_blocks_1104 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Syntax.Machine.retS
d_retS_1172 ::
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
  T_VState_1088 ->
  [T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_1088
d_retS_1172 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_1172 v3 v6 v7 v8
du_retS_1172 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_1088 ->
  [T_Susp_1064] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_1088
du_retS_1172 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_1136 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_1086 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_1114 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_324 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_1128 (coe d_frame_1102 (coe v1))
                              (coe d_vmem_1110 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_1136 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.codeEntry
d_codeEntry_1208 ::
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
  T_Mem_358 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_1208 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_1208 v6
du_codeEntry_1208 ::
  T_Mem_358 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_1208 v0
  = coe du_codeOf_1216 (coe du_outOf_402 (coe v0))
-- Once.LinCore.VCode.Syntax.Machine._.codeOf
d_codeOf_1216 ::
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
  T_Mem_358 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_1216 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_1216 v7
du_codeOf_1216 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_1216 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Syntax.Machine.stepS
d_stepS_1220 ::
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
  [T_VFun_228] -> T_VState_1088 -> T_VState_1088
d_stepS_1220 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_1220 v1 v3 v4 v5 v6 v7
du_stepS_1220 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> T_VState_1088 -> T_VState_1088
du_stepS_1220 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124
         (coe d_loc_364 (coe d_vmem_1110 (coe v5))))
      (coe v5)
      (coe
         du_go_1234 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_1106 (coe v5)))
-- Once.LinCore.VCode.Syntax.Machine._.e
d_e_1230 ::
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
  T_VState_1088 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_1230 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_1230 v7
du_e_1230 ::
  T_VState_1088 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_1230 v0 = coe d_env_1108 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.m
d_m_1232 ::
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
  [T_VFun_228] -> T_VState_1088 -> T_Mem_358
d_m_1232 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_1232 v7
du_m_1232 :: T_VState_1088 -> T_Mem_358
du_m_1232 v0 = coe d_vmem_1110 (coe v0)
-- Once.LinCore.VCode.Syntax.Machine._.go
d_go_1234 ::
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
  [T_VFun_228] -> T_VState_1088 -> T_VCode_188 -> T_VState_1088
d_go_1234 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_1234 v1 v3 v4 v5 v6 v7 v8
du_go_1234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> T_VState_1088 -> T_VCode_188 -> T_VState_1088
du_go_1234 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__192 v7 v8
        -> let v9
                 = coe
                     C_vstate_1114 (coe d_frame_1102 (coe v5))
                     (coe d_blocks_1104 (coe v5)) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_636 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1230 (coe v5)) (coe du_m_1232 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_636 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_1230 (coe v5)) (coe du_m_1232 (coe v5))))
                     (coe d_stack_1112 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_112 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_1140 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_1040 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_1136 (coe v5))
                       (coe du_gets_344 (coe du_e_1230 (coe v5)) (coe v11))
                C_vcallc_122 v10 v11 v12 v13
                  -> coe
                       du_use_416 (coe du_e_1230 (coe v5)) (coe v10)
                       (coe du_m_1232 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_1140 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_1114 (coe d_frame_1102 (coe v5))
                                            (coe d_blocks_1104 (coe v5)) (coe d_code_1106 (coe v5))
                                            (coe d_env_1108 (coe v5))
                                            (coe
                                               du_run_376 (coe v0)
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
                                                  du_withI_386 (coe v14) (coe du_m_1232 (coe v5))))
                                            (coe d_stack_1112 (coe v5)))
                                         (coe du_findFn_1040 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_1136 (coe v5))
                                    (coe
                                       du_codeEntry_1208
                                       (coe
                                          du_run_376 (coe v0)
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
                                          (coe du_withI_386 (coe v14) (coe du_m_1232 (coe v5))))))
                               (coe du_faultS_1136 (coe v5))
                               (coe du_gets_344 (coe du_e_1230 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_1114 (coe d_frame_1102 (coe v5))
                               (coe d_blocks_1104 (coe v5)) (coe d_code_1106 (coe v5))
                               (coe d_env_1108 (coe v5)) (coe v14) (coe d_stack_1112 (coe v5))))
                C_vcallt_184 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_1140 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_1040 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_1136 (coe v5))
                       (coe du_gets_344 (coe du_e_1230 (coe v5)) (coe v11))
                _ -> coe v9)
      C_jmp_196 v7 v8
        -> coe du_jumpS_1160 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_204 v7 v8 v9 v10 v11
        -> coe
             du_use_416 (coe du_e_1230 (coe v5)) (coe v7)
             (coe du_m_1232 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_1160 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_1160 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_1136 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_166
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_1114 (coe d_frame_1102 (coe v5))
                     (coe d_blocks_1104 (coe v5)) (coe d_code_1106 (coe v5))
                     (coe d_env_1108 (coe v5)) (coe v12) (coe d_stack_1112 (coe v5))))
      C_ret_206 v7
        -> coe
             du_retS_1172 (coe v1) (coe v5) (coe d_stack_1112 (coe v5))
             (coe du_gets_344 (coe du_e_1230 (coe v5)) (coe v7))
      C_leave_208
        -> coe
             C_vstate_1114 (coe d_frame_1102 (coe v5))
             (coe d_blocks_1104 (coe v5)) (coe d_code_1106 (coe v5))
             (coe d_env_1108 (coe v5))
             (coe
                C_mem_368
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
                      (coe d_loc_364 (coe du_m_1232 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120
                      (coe d_loc_364 (coe du_m_1232 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122
                      (coe d_loc_364 (coe du_m_1232 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126
                      (coe d_loc_364 (coe du_m_1232 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130
                      (coe d_loc_364 (coe du_m_1232 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132
                      (coe d_loc_364 (coe du_m_1232 (coe v5)))))
                (coe d_alloc_366 (coe du_m_1232 (coe v5))))
             (coe d_stack_1112 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Syntax.Machine.stepsS
d_stepsS_1304 ::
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
  [T_VFun_228] -> Integer -> T_VState_1088 -> T_VState_1088
d_stepsS_1304 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_1304 v1 v3 v4 v5 v6 v7 v8
du_stepsS_1304 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (T_VFun_228 -> Integer) ->
  [T_VFun_228] -> Integer -> T_VState_1088 -> T_VState_1088
du_stepsS_1304 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_1304 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                (coe v7)
                (coe
                   du_stepS_1220 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
