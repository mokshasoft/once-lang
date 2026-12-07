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

module MAlonzo.Code.Once.LinCore.VCode where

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
import qualified MAlonzo.Code.Once.LinCore.Core
import qualified MAlonzo.Code.Once.LinCore.Flat
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode._.Sig
d_Sig_10 a0 = ()
-- Once.LinCore.VCode._.Sig.info
d_info_16 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_16 v0
  = coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v0)
-- Once.LinCore.VCode._.Sig.sA
d_sA_18 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_18 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v0)
-- Once.LinCore.VCode._.Sig.sB
d_sB_20 ::
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_20 v0 = coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v0)
-- Once.LinCore.VCode.VIns
d_VIns_24 a0 a1 = ()
data T_VIns_24
  = C_vmov_32 AgdaAny AgdaAny | C_vld_40 AgdaAny AgdaAny Integer |
    C_vst_48 AgdaAny Integer AgdaAny |
    C_vaddr_56 AgdaAny AgdaAny Integer | C_valloc_62 AgdaAny Integer |
    C_vfree_68 AgdaAny Integer |
    C_vlit_74 MAlonzo.Code.Once.LinCore.Flat.T_Base_46 AgdaAny
              AgdaAny |
    C_vtag_80 AgdaAny Integer |
    C_vcode_84 AgdaAny MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_vop_92 MAlonzo.Code.Once.LinCore.Core.T_Sig_680 [AgdaAny]
             [AgdaAny] |
    C_vnz_98 AgdaAny AgdaAny |
    C_vcall_104 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 [AgdaAny]
                [AgdaAny] |
    C_vcallc_114 AgdaAny Integer [AgdaAny] [AgdaAny] |
    C_vfreec_122 AgdaAny AgdaAny Integer
-- Once.LinCore.VCode.VCode
d_VCode_126 a0 a1 = ()
data T_VCode_126
  = C__'10814'__130 T_VIns_24 T_VCode_126 |
    C_jmp_134 Integer [AgdaAny] |
    C_brt_142 AgdaAny Integer [AgdaAny] Integer [AgdaAny] |
    C_ret_144 [AgdaAny] | C_leave_146
-- Once.LinCore.VCode.VBlock
d_VBlock_150 a0 a1 = ()
data T_VBlock_150 = C_vblock_162 [AgdaAny] T_VCode_126
-- Once.LinCore.VCode.VBlock.params
d_params_158 :: T_VBlock_150 -> [AgdaAny]
d_params_158 v0
  = case coe v0 of
      C_vblock_162 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VBlock.body
d_body_160 :: T_VBlock_150 -> T_VCode_126
d_body_160 v0
  = case coe v0 of
      C_vblock_162 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun
d_VFun_166 a0 a1 = ()
data T_VFun_166
  = C_vfun_190 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
               [AgdaAny] T_VCode_126 [T_VBlock_150]
-- Once.LinCore.VCode.VFun.name
d_name_180 ::
  T_VFun_166 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_180 v0
  = case coe v0 of
      C_vfun_190 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.frame
d_frame_182 :: T_VFun_166 -> Integer
d_frame_182 v0
  = case coe v0 of
      C_vfun_190 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.params
d_params_184 :: T_VFun_166 -> [AgdaAny]
d_params_184 v0
  = case coe v0 of
      C_vfun_190 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.entry
d_entry_186 :: T_VFun_166 -> T_VCode_126
d_entry_186 v0
  = case coe v0 of
      C_vfun_190 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.blocks
d_blocks_188 :: T_VFun_166 -> [T_VBlock_150]
d_blocks_188 v0
  = case coe v0 of
      C_vfun_190 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.W
d_W_212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  ()
d_W_212 = erased
-- Once.LinCore.VCode.Step.Env
d_Env_214 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  ()
d_Env_214 = erased
-- Once.LinCore.VCode.Step.set
d_set_216 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_216 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_216 v3 v5 v6 v7 v8
du_set_216 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_216 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Step.sets
d_sets_226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_226 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_226 v3 v5 v6 v7
du_sets_226 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_226 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_226 (coe v0)
                    (coe du_set_216 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.gets
d_gets_246 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_246 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_246 v5 v6
du_gets_246 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_246 v0 v1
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
                  (coe du_gets_246 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.Mem
d_Mem_260 a0 a1 a2 a3 a4 = ()
data T_Mem_260
  = C_mem_270 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_580
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_882
-- Once.LinCore.VCode.Step.Mem.loc
d_loc_266 ::
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_580
d_loc_266 v0
  = case coe v0 of
      C_mem_270 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.Mem.alloc
d_alloc_268 ::
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_882
d_alloc_268 v0
  = case coe v0 of
      C_mem_270 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.faultM
d_faultM_272 :: T_Mem_260 -> T_Mem_260
d_faultM_272 v0
  = case coe v0 of
      C_mem_270 v1 v2
        -> coe
             C_mem_270
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.run
d_run_278 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Mem_260 -> T_Mem_260
d_run_278 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_278 v1 v5 v6
du_run_278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Mem_260 -> T_Mem_260
du_run_278 v0 v1 v2
  = case coe v2 of
      C_mem_270 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1102 (coe v0)
                (coe v1) (coe v3) (coe v4))
             (coe
                C_mem_270
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6028
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6028
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_270
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.withI
d_withI_288 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
d_withI_288 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_288 v5 v6
du_withI_288 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
du_withI_288 v0 v1
  = case coe v1 of
      C_mem_270 v2 v3
        -> coe
             C_mem_270
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_176
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_604 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_610 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.withO
d_withO_290 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
d_withO_290 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_290 v5 v6
du_withO_290 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
du_withO_290 v0 v1
  = case coe v1 of
      C_mem_270 v2 v3
        -> coe
             C_mem_270
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_176
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_604 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_610 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.outOf
d_outOf_304 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_304 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_304 v5
du_outOf_304 ::
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_304 v0
  = case coe v0 of
      C_mem_270 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_164
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.named
d_named_308 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_308 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_308 v3 v5 v6 v7
du_named_308 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_308 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_216 (coe v0) (coe v2) (coe v1) (coe du_outOf_304 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Step.use
d_use_318 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_260 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_260 -> AgdaAny) -> AgdaAny
d_use_318 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_318 v6 v7 v8 v9 v10
du_use_318 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_260 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_260 -> AgdaAny) -> AgdaAny
du_use_318 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_270
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
                  (coe d_loc_266 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
                  (coe d_loc_266 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
                  (coe d_loc_266 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
                  (coe d_loc_266 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608
                  (coe d_loc_266 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
            (coe d_alloc_268 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Step.bufIn
d_bufIn_330 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
d_bufIn_330 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_330 v1 v5 v6 v7
du_bufIn_330 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
du_bufIn_330 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_330 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_278 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v1)))
                (coe du_withO_290 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.bufOut
d_bufOut_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_344 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_344 v1 v5 v6 v7
du_bufOut_344 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_344 v0 v1 v2 v3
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
                      du_outOf_304
                      (coe
                         du_run_278 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_bufOut_344 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_278 (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968
                                     (coe v1)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v3)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_bufOut_344 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_278 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2968 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Step.Kind
d_Kind_360 a0 a1 a2 a3 a4 = ()
data T_Kind_360 = C_k'45'reg_362 | C_k'45'mem_364 | C_k'45'none_366
-- Once.LinCore.VCode.Step.kind
d_kind_370 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_360
d_kind_370 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_370 v6
du_kind_370 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_360
du_kind_370 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_366
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_366
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_362
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_362
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_364
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_364
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.argM
d_argM_372 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  T_Kind_360 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
d_argM_372 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_372 v1 v5 v6 v7
du_argM_372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_360 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
du_argM_372 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_362
        -> case coe v2 of
             []
               -> coe
                    C_mem_270
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
                          (coe d_loc_266 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
                          (coe d_loc_266 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
                          (coe d_loc_266 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
                          (coe d_loc_266 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608
                          (coe d_loc_266 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                    (coe d_alloc_268 (coe v3))
             (:) v4 v5 -> coe du_withI_288 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_364
        -> coe
             du_run_278 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_278 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_366
        -> coe
             du_run_278 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2976
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_278 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.ansM
d_ansM_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  T_Kind_360 -> Integer -> T_Mem_260 -> T_Mem_260
d_ansM_388 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_388 v1 v5 v6 v7
du_ansM_388 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_360 -> Integer -> T_Mem_260 -> T_Mem_260
du_ansM_388 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_362 -> coe v3
      C_k'45'mem_364
        -> coe
             du_run_278 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2980
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_366 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.ansOut
d_ansOut_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  T_Kind_360 ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_402 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_402 v1 v5 v6 v7 v8
du_ansOut_402 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_360 ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_402 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_362
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_304 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_364
        -> coe du_bufOut_344 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_366
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.opRun
d_opRun_422 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_422 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_422 v1 v5 v6 v7 v8
du_opRun_422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_422 v0 v1 v2 v3 v4
  = coe
      du_ansOut_402 (coe v0)
      (coe
         du_kind_370
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_278 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3006
            (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1)))
         (coe
            du_ansM_388 (coe v0)
            (coe
               du_kind_370
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_372 (coe v0)
               (coe
                  du_kind_370
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_330 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Step.nzRun
d_nzRun_440 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
d_nzRun_440 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_440 v1 v5 v6
du_nzRun_440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
du_nzRun_440 v0 v1 v2
  = let v3
          = coe
              C_mem_270
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
                    (coe d_loc_266 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
                    (coe d_loc_266 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
                    (coe d_loc_266 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
                    (coe d_loc_266 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608
                    (coe d_loc_266 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
              (coe d_alloc_268 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_278 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3012
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_542))
                       (coe
                          du_withO_290
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Step.stepI
d_stepI_450 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_450 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_450 v1 v3 v4 v5 v6 v7
du_stepI_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_450 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_32 v6 v7
        -> coe
             du_use_318 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_216 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_40 v6 v7 v8
        -> coe
             du_use_318 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_308 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_278 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_288 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_48 v6 v7 v8
        -> coe
             du_use_318 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_318 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_278 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2998
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_290 (coe v10) (coe du_withI_288 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_56 v6 v7 v8
        -> coe
             du_use_318 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_308 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_278 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2982
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_288 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_62 v6 v7
        -> coe
             du_named_308 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_278 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3010
                   (coe v7))
                (coe v5))
      C_vfree_68 v6 v7
        -> coe
             du_use_318 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_278 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3016
                           (coe v7))
                        (coe du_withI_288 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_74 v6 v7 v8
        -> coe
             du_named_308 (coe v1) (coe v7) (coe v4)
             (coe du_run_278 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_80 v6 v7
        -> coe
             du_named_308 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_278 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_2984 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_84 v6 v7
        -> coe
             du_named_308 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_278 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_2992 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vop_92 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_sets_226 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_opRun_422 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_opRun_422 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_270
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
                         (coe d_loc_266 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
                         (coe d_loc_266 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
                         (coe d_loc_266 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
                         (coe d_loc_266 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608
                         (coe d_loc_266 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                   (coe d_alloc_268 (coe v5))))
             (coe du_gets_246 (coe v4) (coe v7))
      C_vnz_98 v6 v7
        -> coe
             du_use_318 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_308 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_440 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_104 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_270
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
                      (coe d_loc_266 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
                      (coe d_loc_266 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
                      (coe d_loc_266 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
                      (coe d_loc_266 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608
                      (coe d_loc_266 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe d_alloc_268 (coe v5)))
      C_vcallc_114 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_270
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
                      (coe d_loc_266 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
                      (coe d_loc_266 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
                      (coe d_loc_266 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
                      (coe d_loc_266 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608
                      (coe d_loc_266 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe d_alloc_268 (coe v5)))
      C_vfreec_122 v6 v7 v8
        -> coe
             du_use_318 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_318 (coe v4) (coe v7) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_278 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3020
                                   (coe v8))
                                (coe
                                   du_withI_288 (coe v10) (coe du_withO_290 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine._.Env
d_Env_636 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) -> ()
d_Env_636 = erased
-- Once.LinCore.VCode.Machine._.Kind
d_Kind_638 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Machine._.Mem
d_Mem_640 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Machine._.W
d_W_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) -> ()
d_W_644 = erased
-- Once.LinCore.VCode.Machine._.ansM
d_ansM_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_Kind_360 -> Integer -> T_Mem_260 -> T_Mem_260
d_ansM_646 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_646 v1
du_ansM_646 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_360 -> Integer -> T_Mem_260 -> T_Mem_260
du_ansM_646 v0 = coe du_ansM_388 (coe v0)
-- Once.LinCore.VCode.Machine._.ansOut
d_ansOut_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_Kind_360 ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_648 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_648 v1
du_ansOut_648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_360 ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_648 v0 = coe du_ansOut_402 (coe v0)
-- Once.LinCore.VCode.Machine._.argM
d_argM_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_Kind_360 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
d_argM_650 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_650 v1
du_argM_650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_360 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
du_argM_650 v0 = coe du_argM_372 (coe v0)
-- Once.LinCore.VCode.Machine._.bufIn
d_bufIn_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
d_bufIn_652 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_652 v1
du_bufIn_652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_260 -> T_Mem_260
du_bufIn_652 v0 = coe du_bufIn_330 (coe v0)
-- Once.LinCore.VCode.Machine._.bufOut
d_bufOut_654 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_654 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_654 v1
du_bufOut_654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_654 v0 = coe du_bufOut_344 (coe v0)
-- Once.LinCore.VCode.Machine._.faultM
d_faultM_656 :: T_Mem_260 -> T_Mem_260
d_faultM_656 = coe d_faultM_272
-- Once.LinCore.VCode.Machine._.gets
d_gets_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_658 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_658
du_gets_658 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_658 = coe du_gets_246
-- Once.LinCore.VCode.Machine._.kind
d_kind_666 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_360
d_kind_666 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_666
du_kind_666 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_360
du_kind_666 v0 v1 = coe du_kind_370 v1
-- Once.LinCore.VCode.Machine._.named
d_named_670 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_670 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_670 v3
du_named_670 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_670 v0 = coe du_named_308 (coe v0)
-- Once.LinCore.VCode.Machine._.nzRun
d_nzRun_672 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
d_nzRun_672 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_672 v1
du_nzRun_672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
du_nzRun_672 v0 = coe du_nzRun_440 (coe v0)
-- Once.LinCore.VCode.Machine._.opRun
d_opRun_674 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_674 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_674 v1
du_opRun_674 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_674 v0 = coe du_opRun_422 (coe v0)
-- Once.LinCore.VCode.Machine._.outOf
d_outOf_676 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_676 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_676
du_outOf_676 ::
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_676 = coe du_outOf_304
-- Once.LinCore.VCode.Machine._.run
d_run_678 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Mem_260 -> T_Mem_260
d_run_678 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_678 v1
du_run_678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994 ->
  T_Mem_260 -> T_Mem_260
du_run_678 v0 = coe du_run_278 (coe v0)
-- Once.LinCore.VCode.Machine._.set
d_set_680 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_680 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_680 v3
du_set_680 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_680 v0 = coe du_set_216 (coe v0)
-- Once.LinCore.VCode.Machine._.sets
d_sets_682 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_682 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_682 v3
du_sets_682 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_682 v0 = coe du_sets_226 (coe v0)
-- Once.LinCore.VCode.Machine._.stepI
d_stepI_684 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_684 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_684 v1 v3 v4
du_stepI_684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_260 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_684 v0 v1 v2 = coe du_stepI_450 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Machine._.use
d_use_686 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_260 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_260 -> AgdaAny) -> AgdaAny
d_use_686 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_686
du_use_686 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_260 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_260 -> AgdaAny) -> AgdaAny
du_use_686 v0 v1 v2 v3 v4 v5 = coe du_use_318 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Machine._.withI
d_withI_688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
d_withI_688 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_688
du_withI_688 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
du_withI_688 = coe du_withI_288
-- Once.LinCore.VCode.Machine._.withO
d_withO_690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
d_withO_690 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_690
du_withO_690 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_260 -> T_Mem_260
du_withO_690 = coe du_withO_290
-- Once.LinCore.VCode.Machine._.Mem.alloc
d_alloc_702 ::
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_882
d_alloc_702 v0 = coe d_alloc_268 (coe v0)
-- Once.LinCore.VCode.Machine._.Mem.loc
d_loc_704 ::
  T_Mem_260 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_580
d_loc_704 v0 = coe d_loc_266 (coe v0)
-- Once.LinCore.VCode.Machine.VProg
d_VProg_720 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) -> ()
d_VProg_720 = erased
-- Once.LinCore.VCode.Machine.findFn
d_findFn_722 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_166
d_findFn_722 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_722 v6 v7
du_findFn_722 ::
  [T_VFun_166] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_166
du_findFn_722 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_180 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_722 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.blockAt
d_blockAt_732 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VBlock_150] -> Integer -> Maybe T_VBlock_150
d_blockAt_732 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_blockAt_732 v6 v7
du_blockAt_732 :: [T_VBlock_150] -> Integer -> Maybe T_VBlock_150
du_blockAt_732 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_732 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp
d_Susp_746 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_746
  = C_susp_768 Integer [T_VBlock_150]
               (AgdaAny ->
                Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
               T_VCode_126 [AgdaAny]
-- Once.LinCore.VCode.Machine.Susp.sframe
d_sframe_758 :: T_Susp_746 -> Integer
d_sframe_758 v0
  = case coe v0 of
      C_susp_768 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.sblocks
d_sblocks_760 :: T_Susp_746 -> [T_VBlock_150]
d_sblocks_760 v0
  = case coe v0 of
      C_susp_768 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.senv
d_senv_762 ::
  T_Susp_746 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_762 v0
  = case coe v0 of
      C_susp_768 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.scode
d_scode_764 :: T_Susp_746 -> T_VCode_126
d_scode_764 v0
  = case coe v0 of
      C_susp_768 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.sres
d_sres_766 :: T_Susp_746 -> [AgdaAny]
d_sres_766 v0
  = case coe v0 of
      C_susp_768 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState
d_VState_770 a0 a1 a2 a3 a4 a5 = ()
data T_VState_770
  = C_vstate_796 Integer [T_VBlock_150] T_VCode_126
                 (AgdaAny ->
                  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                 T_Mem_260 [T_Susp_746]
-- Once.LinCore.VCode.Machine.VState.frame
d_frame_784 :: T_VState_770 -> Integer
d_frame_784 v0
  = case coe v0 of
      C_vstate_796 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.blocks
d_blocks_786 :: T_VState_770 -> [T_VBlock_150]
d_blocks_786 v0
  = case coe v0 of
      C_vstate_796 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.code
d_code_788 :: T_VState_770 -> T_VCode_126
d_code_788 v0
  = case coe v0 of
      C_vstate_796 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.env
d_env_790 ::
  T_VState_770 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_790 v0
  = case coe v0 of
      C_vstate_796 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.vmem
d_vmem_792 :: T_VState_770 -> T_Mem_260
d_vmem_792 v0
  = case coe v0 of
      C_vstate_796 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.stack
d_stack_794 :: T_VState_770 -> [T_Susp_746]
d_stack_794 v0
  = case coe v0 of
      C_vstate_796 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.∅
d_'8709'_798 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_'8709'_798 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_798
du_'8709'_798 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_798 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Machine.enterM
d_enterM_800 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) -> Integer -> T_Mem_260 -> T_Mem_260
d_enterM_800 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_enterM_800 v1 v6 v7
du_enterM_800 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_260 -> T_Mem_260
du_enterM_800 v0 v1 v2
  = case coe v2 of
      C_mem_270 v3 v4
        -> coe
             C_mem_270
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_1134 (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600 (coe v3))
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_124 v0
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_124 v0
                         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_996
                            (coe v4))
                         (1 :: Integer))
                      v1)
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_604 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_610 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_grow'45'frame_1674 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'call_1212 (coe v0)
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.leaveM
d_leaveM_810 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) -> Integer -> T_Mem_260 -> T_Mem_260
d_leaveM_810 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_810 v6 v7
du_leaveM_810 :: Integer -> T_Mem_260 -> T_Mem_260
du_leaveM_810 v0 v1
  = case coe v1 of
      C_mem_270 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_1000
                   (coe v3)))
             (coe
                C_mem_270 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1228
                   (coe v3)))
             (coe
                C_mem_270
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.faultS
d_faultS_818 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) -> T_VState_770 -> T_VState_770
d_faultS_818 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_818 v6
du_faultS_818 :: T_VState_770 -> T_VState_770
du_faultS_818 v0
  = coe
      C_vstate_796 (coe d_frame_784 (coe v0)) (coe d_blocks_786 (coe v0))
      (coe d_code_788 (coe v0)) (coe d_env_790 (coe v0))
      (coe
         C_mem_270
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
               (coe d_loc_266 (coe d_vmem_792 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
               (coe d_loc_266 (coe d_vmem_792 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
               (coe d_loc_266 (coe d_vmem_792 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
               (coe d_loc_266 (coe d_vmem_792 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_608
               (coe d_loc_266 (coe d_vmem_792 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
         (coe d_alloc_268 (coe d_vmem_792 (coe v0))))
      (coe d_stack_794 (coe v0))
-- Once.LinCore.VCode.Machine.callS
d_callS_822 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_VState_770 ->
  Maybe T_VFun_166 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_126 -> [AgdaAny] -> T_VState_770
d_callS_822 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_822 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_166 -> Integer) ->
  T_VState_770 ->
  Maybe T_VFun_166 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_126 -> [AgdaAny] -> T_VState_770
du_callS_822 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_796 (coe v2 v8) (coe d_blocks_188 (coe v8))
             (coe d_entry_186 (coe v8))
             (coe
                du_sets_226 (coe v1) (\ v9 -> coe du_'8709'_798)
                (coe d_params_184 (coe v8)) (coe v5))
             (coe du_enterM_800 (coe v0) (coe v2 v8) (coe d_vmem_792 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_768 (coe d_frame_784 (coe v3)) (coe d_blocks_786 (coe v3))
                   (coe d_env_790 (coe v3)) (coe v6) (coe v7))
                (coe d_stack_794 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_818 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.jumpS
d_jumpS_842 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_VState_770 -> Integer -> [AgdaAny] -> T_VState_770
d_jumpS_842 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_842 v3 v6 v7 v8
du_jumpS_842 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_770 -> Integer -> [AgdaAny] -> T_VState_770
du_jumpS_842 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_796 (coe d_frame_784 (coe v1)) (coe d_blocks_786 (coe v1))
                (coe d_body_160 (coe v4))
                (coe
                   du_sets_226 (coe v0) (coe d_env_790 (coe v1))
                   (coe d_params_158 (coe v4)) (coe v5))
                (coe d_vmem_792 (coe v1)) (coe d_stack_794 (coe v1)))
           (coe du_faultS_818 (coe v1))
           (coe du_gets_246 (coe d_env_790 (coe v1)) (coe v3)))
      (coe du_faultS_818 (coe v1))
      (coe du_blockAt_732 (coe d_blocks_786 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Machine.retS
d_retS_854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_VState_770 ->
  [T_Susp_746] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_770
d_retS_854 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_854 v3 v6 v7 v8
du_retS_854 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_770 ->
  [T_Susp_746] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_770
du_retS_854 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_818 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_768 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_796 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_226 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_810 (coe d_frame_784 (coe v1)) (coe d_vmem_792 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_818 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.codeEntry
d_codeEntry_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_Mem_260 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_890 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_890 v6
du_codeEntry_890 ::
  T_Mem_260 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_890 v0 = coe du_codeOf_898 (coe du_outOf_304 (coe v0))
-- Once.LinCore.VCode.Machine._.codeOf
d_codeOf_898 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  T_Mem_260 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_898 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_898 v7
du_codeOf_898 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_898 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Machine.stepS
d_stepS_902 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] -> T_VState_770 -> T_VState_770
d_stepS_902 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_902 v1 v3 v4 v5 v6 v7
du_stepS_902 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] -> T_VState_770 -> T_VState_770
du_stepS_902 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_604
         (coe d_loc_266 (coe d_vmem_792 (coe v5))))
      (coe v5)
      (coe
         du_go_916 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_788 (coe v5)))
-- Once.LinCore.VCode.Machine._.e
d_e_912 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] ->
  T_VState_770 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_912 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_912 v7
du_e_912 ::
  T_VState_770 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_912 v0 = coe d_env_790 (coe v0)
-- Once.LinCore.VCode.Machine._.m
d_m_914 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] -> T_VState_770 -> T_Mem_260
d_m_914 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_914 v7
du_m_914 :: T_VState_770 -> T_Mem_260
du_m_914 v0 = coe d_vmem_792 (coe v0)
-- Once.LinCore.VCode.Machine._.go
d_go_916 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] -> T_VState_770 -> T_VCode_126 -> T_VState_770
d_go_916 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_916 v1 v3 v4 v5 v6 v7 v8
du_go_916 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] -> T_VState_770 -> T_VCode_126 -> T_VState_770
du_go_916 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__130 v7 v8
        -> let v9
                 = coe
                     C_vstate_796 (coe d_frame_784 (coe v5)) (coe d_blocks_786 (coe v5))
                     (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_450 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_912 (coe v5)) (coe du_m_914 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_450 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_912 (coe v5)) (coe du_m_914 (coe v5))))
                     (coe d_stack_794 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_104 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_822 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_722 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_818 (coe v5))
                       (coe du_gets_246 (coe du_e_912 (coe v5)) (coe v11))
                C_vcallc_114 v10 v11 v12 v13
                  -> coe
                       du_use_318 (coe du_e_912 (coe v5)) (coe v10)
                       (coe du_m_914 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_822 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_796 (coe d_frame_784 (coe v5))
                                            (coe d_blocks_786 (coe v5)) (coe d_code_788 (coe v5))
                                            (coe d_env_790 (coe v5))
                                            (coe
                                               du_run_278 (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                                                     (coe
                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                        (coe v11)))
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                               (coe du_withI_288 (coe v14) (coe du_m_914 (coe v5))))
                                            (coe d_stack_794 (coe v5)))
                                         (coe du_findFn_722 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_818 (coe v5))
                                    (coe
                                       du_codeEntry_890
                                       (coe
                                          du_run_278 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2996
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2978
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2970
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                   (coe v11)))
                                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                          (coe du_withI_288 (coe v14) (coe du_m_914 (coe v5))))))
                               (coe du_faultS_818 (coe v5))
                               (coe du_gets_246 (coe du_e_912 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_796 (coe d_frame_784 (coe v5)) (coe d_blocks_786 (coe v5))
                               (coe d_code_788 (coe v5)) (coe d_env_790 (coe v5)) (coe v14)
                               (coe d_stack_794 (coe v5))))
                _ -> coe v9)
      C_jmp_134 v7 v8
        -> coe du_jumpS_842 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_142 v7 v8 v9 v10 v11
        -> coe
             du_use_318 (coe du_e_912 (coe v5)) (coe v7) (coe du_m_914 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_842 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_842 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_818 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_128
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_796 (coe d_frame_784 (coe v5)) (coe d_blocks_786 (coe v5))
                     (coe d_code_788 (coe v5)) (coe d_env_790 (coe v5)) (coe v12)
                     (coe d_stack_794 (coe v5))))
      C_ret_144 v7
        -> coe
             du_retS_854 (coe v1) (coe v5) (coe d_stack_794 (coe v5))
             (coe du_gets_246 (coe du_e_912 (coe v5)) (coe v7))
      C_leave_146
        -> coe
             C_vstate_796 (coe d_frame_784 (coe v5)) (coe d_blocks_786 (coe v5))
             (coe d_code_788 (coe v5)) (coe d_env_790 (coe v5))
             (coe
                C_mem_270
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_612
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_598
                      (coe d_loc_266 (coe du_m_914 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_600
                      (coe d_loc_266 (coe du_m_914 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_602
                      (coe d_loc_266 (coe du_m_914 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_606
                      (coe d_loc_266 (coe du_m_914 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_610
                      (coe d_loc_266 (coe du_m_914 (coe v5)))))
                (coe d_alloc_268 (coe du_m_914 (coe v5))))
             (coe d_stack_794 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.stepsS
d_stepsS_976 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] -> Integer -> T_VState_770 -> T_VState_770
d_stepsS_976 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_976 v1 v3 v4 v5 v6 v7 v8
du_stepsS_976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2994) ->
  (T_VFun_166 -> Integer) ->
  [T_VFun_166] -> Integer -> T_VState_770 -> T_VState_770
du_stepsS_976 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_976 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe
                   du_stepS_902 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
