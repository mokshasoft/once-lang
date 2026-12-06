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
    C_vcallc_114 AgdaAny Integer [AgdaAny] [AgdaAny]
-- Once.LinCore.VCode.VCode
d_VCode_118 a0 a1 = ()
data T_VCode_118
  = C__'10814'__122 T_VIns_24 T_VCode_118 |
    C_jmp_126 Integer [AgdaAny] |
    C_brt_134 AgdaAny Integer [AgdaAny] Integer [AgdaAny] |
    C_ret_136 [AgdaAny] | C_leave_138
-- Once.LinCore.VCode.VBlock
d_VBlock_142 a0 a1 = ()
data T_VBlock_142 = C_vblock_154 [AgdaAny] T_VCode_118
-- Once.LinCore.VCode.VBlock.params
d_params_150 :: T_VBlock_142 -> [AgdaAny]
d_params_150 v0
  = case coe v0 of
      C_vblock_154 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VBlock.body
d_body_152 :: T_VBlock_142 -> T_VCode_118
d_body_152 v0
  = case coe v0 of
      C_vblock_154 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun
d_VFun_158 a0 a1 = ()
data T_VFun_158
  = C_vfun_182 MAlonzo.Code.Once.CCC.Label.T_EntryId_22 Integer
               [AgdaAny] T_VCode_118 [T_VBlock_142]
-- Once.LinCore.VCode.VFun.name
d_name_172 ::
  T_VFun_158 -> MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_172 v0
  = case coe v0 of
      C_vfun_182 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.frame
d_frame_174 :: T_VFun_158 -> Integer
d_frame_174 v0
  = case coe v0 of
      C_vfun_182 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.params
d_params_176 :: T_VFun_158 -> [AgdaAny]
d_params_176 v0
  = case coe v0 of
      C_vfun_182 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.entry
d_entry_178 :: T_VFun_158 -> T_VCode_118
d_entry_178 v0
  = case coe v0 of
      C_vfun_182 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.VFun.blocks
d_blocks_180 :: T_VFun_158 -> [T_VBlock_142]
d_blocks_180 v0
  = case coe v0 of
      C_vfun_182 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.W
d_W_204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  ()
d_W_204 = erased
-- Once.LinCore.VCode.Step.Env
d_Env_206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  ()
d_Env_206 = erased
-- Once.LinCore.VCode.Step.set
d_set_208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_208 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_set_208 v3 v5 v6 v7 v8
du_set_208 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_208 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
         (coe v0 v4 v2))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
      (coe v1 v4)
-- Once.LinCore.VCode.Step.sets
d_sets_218 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_218 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_sets_218 v3 v5 v6 v7
du_sets_218 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_218 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v1
      (:) v4 v5
        -> case coe v3 of
             [] -> coe v1
             (:) v6 v7
               -> coe
                    du_sets_218 (coe v0)
                    (coe du_set_208 (coe v0) (coe v1) (coe v4) (coe v6)) (coe v5)
                    (coe v7)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.gets
d_gets_238 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_238 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_gets_238 v5 v6
du_gets_238 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_238 v0 v1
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
                  (coe du_gets_238 (coe v0) (coe v3)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) (coe v0 v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.Mem
d_Mem_252 a0 a1 a2 a3 a4 = ()
data T_Mem_252
  = C_mem_262 MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_554
              MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_750
-- Once.LinCore.VCode.Step.Mem.loc
d_loc_258 ::
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_554
d_loc_258 v0
  = case coe v0 of
      C_mem_262 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.Mem.alloc
d_alloc_260 ::
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_750
d_alloc_260 v0
  = case coe v0 of
      C_mem_262 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.faultM
d_faultM_264 :: T_Mem_252 -> T_Mem_252
d_faultM_264 v0
  = case coe v0 of
      C_mem_262 v1 v2
        -> coe
             C_mem_262
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580 (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582 (coe v1))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.run
d_run_270 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  T_Mem_252 -> T_Mem_252
d_run_270 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_run_270 v1 v5 v6
du_run_270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  T_Mem_252 -> T_Mem_252
du_run_270 v0 v1 v2
  = case coe v2 of
      C_mem_262 v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.du_gate'45'ok_1036 (coe v1)
                (coe v3) (coe v4))
             (coe
                C_mem_262
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_4668
                      (coe v0) (coe v1) (coe v3) (coe v4)))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_4668
                      (coe v0) (coe v1) (coe v3) (coe v4))))
             (coe
                C_mem_262
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580 (coe v3))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582 (coe v3))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.withI
d_withI_280 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
d_withI_280 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withI_280 v5 v6
du_withI_280 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
du_withI_280 v0 v1
  = case coe v1 of
      C_mem_262 v2 v3
        -> coe
             C_mem_262
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_176
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_578 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_584 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.withO
d_withO_282 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
d_withO_282 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 = du_withO_282 v5 v6
du_withO_282 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
du_withO_282 v0 v1
  = case coe v1 of
      C_mem_262 v2 v3
        -> coe
             C_mem_262
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_176
                   (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v0)
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_578 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582 (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_584 (coe v2)))
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.outOf
d_outOf_296 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_296 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_outOf_296 v5
du_outOf_296 ::
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_296 v0
  = case coe v0 of
      C_mem_262 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_164
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572 (coe v1))
             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.named
d_named_300 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_300 ~v0 ~v1 ~v2 v3 ~v4 v5 v6 v7 = du_named_300 v3 v5 v6 v7
du_named_300 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_300 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         du_set_208 (coe v0) (coe v2) (coe v1) (coe du_outOf_296 (coe v3)))
      (coe v3)
-- Once.LinCore.VCode.Step.use
d_use_310 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_252 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_252 -> AgdaAny) -> AgdaAny
d_use_310 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 v8 v9 v10
  = du_use_310 v6 v7 v8 v9 v10
du_use_310 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_252 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_252 -> AgdaAny) -> AgdaAny
du_use_310 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 v3
      (coe
         v4
         (coe
            C_mem_262
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
                  (coe d_loc_258 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
                  (coe d_loc_258 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
                  (coe d_loc_258 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
                  (coe d_loc_258 (coe v2)))
               (coe
                  MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582
                  (coe d_loc_258 (coe v2)))
               (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
            (coe d_alloc_260 (coe v2))))
      (coe v0 v1)
-- Once.LinCore.VCode.Step.bufIn
d_bufIn_322 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
d_bufIn_322 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_bufIn_322 v1 v5 v6 v7
du_bufIn_322 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
du_bufIn_322 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe v3
      (:) v4 v5
        -> coe
             du_bufIn_322 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
             (coe v5)
             (coe
                du_run_270 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2852
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2822 (coe v1)))
                (coe du_withO_282 (coe v4) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.bufOut
d_bufOut_336 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_336 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_bufOut_336 v1 v5 v6 v7
du_bufOut_336 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_336 v0 v1 v2 v3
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
                      du_outOf_296
                      (coe
                         du_run_270 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2832
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2822 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         du_bufOut_336 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                         (coe v4)
                         (coe
                            du_run_270 (coe v0)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2832
                                  (coe
                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2822
                                     (coe v1)))
                               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                            (coe v3)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe
                      du_bufOut_336 (coe v0) (coe addInt (coe (1 :: Integer)) (coe v1))
                      (coe v4)
                      (coe
                         du_run_270 (coe v0)
                         (coe
                            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2832
                               (coe
                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_2822 (coe v1)))
                            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                         (coe v3)))))
-- Once.LinCore.VCode.Step.Kind
d_Kind_352 a0 a1 a2 a3 a4 = ()
data T_Kind_352 = C_k'45'reg_354 | C_k'45'mem_356 | C_k'45'none_358
-- Once.LinCore.VCode.Step.kind
d_kind_362 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_352
d_kind_362 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_kind_362 v6
du_kind_362 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_352
du_kind_362 v0
  = case coe v0 of
      MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94 -> coe C_k'45'none_358
      MAlonzo.Code.Once.Spec.Type.C_b'45'Void_96 -> coe C_k'45'none_358
      MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98 -> coe C_k'45'reg_354
      MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100 -> coe C_k'45'reg_354
      MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v3 v4
        -> coe C_k'45'mem_356
      MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v3 v4
        -> coe C_k'45'mem_356
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.argM
d_argM_364 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  T_Kind_352 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
d_argM_364 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_argM_364 v1 v5 v6 v7
du_argM_364 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_352 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
du_argM_364 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_354
        -> case coe v2 of
             []
               -> coe
                    C_mem_262
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
                          (coe d_loc_258 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
                          (coe d_loc_258 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
                          (coe d_loc_258 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
                          (coe d_loc_258 (coe v3)))
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582
                          (coe d_loc_258 (coe v3)))
                       (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                    (coe d_alloc_260 (coe v3))
             (:) v4 v5 -> coe du_withI_280 (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_k'45'mem_356
        -> coe
             du_run_270 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2830
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_270 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2834
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      C_k'45'none_358
        -> coe
             du_run_270 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_2830
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
             (coe
                du_run_270 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2834
                      (coe (0 :: Integer)))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.ansM
d_ansM_380 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  T_Kind_352 -> Integer -> T_Mem_252 -> T_Mem_252
d_ansM_380 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 = du_ansM_380 v1 v5 v6 v7
du_ansM_380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_352 -> Integer -> T_Mem_252 -> T_Mem_252
du_ansM_380 v0 v1 v2 v3
  = case coe v1 of
      C_k'45'reg_354 -> coe v3
      C_k'45'mem_356
        -> coe
             du_run_270 (coe v0)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_2834
                   (coe v2))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             (coe v3)
      C_k'45'none_358 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.ansOut
d_ansOut_394 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  T_Kind_352 ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_394 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_ansOut_394 v1 v5 v6 v7 v8
du_ansOut_394 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_352 ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_394 v0 v1 v2 v3 v4
  = case coe v1 of
      C_k'45'reg_354
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe du_outOf_296 (coe v4))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             (coe v4)
      C_k'45'mem_356
        -> coe du_bufOut_336 (coe v0) (coe v2) (coe v3) (coe v4)
      C_k'45'none_358
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Step.opRun
d_opRun_414 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_414 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_opRun_414 v1 v5 v6 v7 v8
du_opRun_414 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_414 v0 v1 v2 v3 v4
  = coe
      du_ansOut_394 (coe v0)
      (coe
         du_kind_362
         (coe
            MAlonzo.Code.Once.SigOp.Info.d_conB_122
            (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_length_268 v2) (coe v3)
      (coe
         du_run_270 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_2860
            (coe MAlonzo.Code.Once.LinCore.Core.d_sA_688 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.d_sB_690 (coe v1))
            (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1)))
         (coe
            du_ansM_380 (coe v0)
            (coe
               du_kind_362
               (coe
                  MAlonzo.Code.Once.SigOp.Info.d_conB_122
                  (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
            (coe MAlonzo.Code.Data.List.Base.du_length_268 v2)
            (coe
               du_argM_364 (coe v0)
               (coe
                  du_kind_362
                  (coe
                     MAlonzo.Code.Once.SigOp.Info.d_baseA_120
                     (coe MAlonzo.Code.Once.LinCore.Core.d_info_692 (coe v1))))
               (coe v2)
               (coe
                  du_bufIn_322 (coe v0) (coe (0 :: Integer)) (coe v2) (coe v4)))))
-- Once.LinCore.VCode.Step.nzRun
d_nzRun_432 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
d_nzRun_432 ~v0 v1 ~v2 ~v3 ~v4 v5 v6 = du_nzRun_432 v1 v5 v6
du_nzRun_432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
du_nzRun_432 v0 v1 v2
  = let v3
          = coe
              C_mem_262
              (coe
                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
                    (coe d_loc_258 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
                    (coe d_loc_258 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
                    (coe d_loc_258 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
                    (coe d_loc_258 (coe v2)))
                 (coe
                    MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582
                    (coe d_loc_258 (coe v2)))
                 (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
              (coe d_alloc_260 (coe v2)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v4 v5 v6
           -> case coe v5 of
                MAlonzo.Code.Once.Type.C_fits'45'int_26
                  -> coe
                       du_run_270 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_2866
                          (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_536))
                       (coe
                          du_withO_282
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74
                             (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v5) (coe v6))
                          (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.LinCore.VCode.Step.stepI
d_stepI_442 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_442 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepI_442 v1 v3 v4 v5 v6 v7
du_stepI_442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_442 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      C_vmov_32 v6 v7
        -> coe
             du_use_310 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe du_set_208 (coe v1) (coe v4) (coe v6) (coe v8)) (coe v5)))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vld_40 v6 v7 v8
        -> coe
             du_use_310 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_300 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_270 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2832
                              (coe
                                 MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2824
                                 (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8)))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_280 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vst_48 v6 v7 v8
        -> coe
             du_use_310 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_use_310 (coe v4) (coe v8) (coe v5)
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                             (coe
                                du_run_270 (coe v0)
                                (coe
                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_2852
                                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
                                   (coe
                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2824
                                      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                      (coe v7)))
                                (coe
                                   du_withO_282 (coe v10) (coe du_withI_280 (coe v9) (coe v5))))))
                     (coe
                        (\ v10 ->
                           coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v10)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_vaddr_56 v6 v7 v8
        -> coe
             du_use_310 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v9 ->
                   coe
                     du_named_300 (coe v1) (coe v6) (coe v4)
                     (coe
                        du_run_270 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                           (coe
                              MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_2836
                              (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56) (coe v8))
                           (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                        (coe du_withI_280 (coe v9) (coe v5)))))
             (coe
                (\ v9 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v9)))
      C_valloc_62 v6 v7
        -> coe
             du_named_300 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_270 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_2864
                   (coe v7))
                (coe v5))
      C_vfree_68 v6 v7
        -> coe
             du_use_310 (coe v4) (coe v6) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                     (coe
                        du_run_270 (coe v0)
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_2870
                           (coe v7))
                        (coe du_withI_280 (coe v8) (coe v5)))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vlit_74 v6 v7 v8
        -> coe
             du_named_300 (coe v1) (coe v7) (coe v4)
             (coe du_run_270 (coe v0) (coe v2 v6 v8) (coe v5))
      C_vtag_80 v6 v7
        -> coe
             du_named_300 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_270 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_2838 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vcode_84 v6 v7
        -> coe
             du_named_300 (coe v1) (coe v6) (coe v4)
             (coe
                du_run_270 (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_2846 (coe v7))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                (coe v5))
      C_vop_92 v6 v7 v8
        -> coe
             MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
             (\ v9 ->
                coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe
                     du_sets_218 (coe v1) (coe v4) (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_opRun_414 (coe v0) (coe v6) (coe v9)
                           (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                     (coe
                        du_opRun_414 (coe v0) (coe v6) (coe v9)
                        (coe MAlonzo.Code.Data.List.Base.du_length_268 v8) (coe v5))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                (coe
                   C_mem_262
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
                         (coe d_loc_258 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
                         (coe d_loc_258 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
                         (coe d_loc_258 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
                         (coe d_loc_258 (coe v5)))
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582
                         (coe d_loc_258 (coe v5)))
                      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                   (coe d_alloc_260 (coe v5))))
             (coe du_gets_238 (coe v4) (coe v7))
      C_vnz_98 v6 v7
        -> coe
             du_use_310 (coe v4) (coe v7) (coe v5)
             (coe
                (\ v8 ->
                   coe
                     du_named_300 (coe v1) (coe v6) (coe v4)
                     (coe du_nzRun_432 (coe v0) (coe v8) (coe v5))))
             (coe
                (\ v8 ->
                   coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) (coe v8)))
      C_vcall_104 v6 v7 v8
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_262
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
                      (coe d_loc_258 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
                      (coe d_loc_258 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
                      (coe d_loc_258 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
                      (coe d_loc_258 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582
                      (coe d_loc_258 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe d_alloc_260 (coe v5)))
      C_vcallc_114 v6 v7 v8 v9
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
             (coe
                C_mem_262
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
                      (coe d_loc_258 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
                      (coe d_loc_258 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
                      (coe d_loc_258 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
                      (coe d_loc_258 (coe v5)))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582
                      (coe d_loc_258 (coe v5)))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe d_alloc_260 (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine._.Env
d_Env_610 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) -> ()
d_Env_610 = erased
-- Once.LinCore.VCode.Machine._.Kind
d_Kind_612 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Machine._.Mem
d_Mem_614 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Machine._.W
d_W_618 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) -> ()
d_W_618 = erased
-- Once.LinCore.VCode.Machine._.ansM
d_ansM_620 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_Kind_352 -> Integer -> T_Mem_252 -> T_Mem_252
d_ansM_620 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansM_620 v1
du_ansM_620 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_352 -> Integer -> T_Mem_252 -> T_Mem_252
du_ansM_620 v0 = coe du_ansM_380 (coe v0)
-- Once.LinCore.VCode.Machine._.ansOut
d_ansOut_622 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_Kind_352 ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ansOut_622 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_ansOut_622 v1
du_ansOut_622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_352 ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_ansOut_622 v0 = coe du_ansOut_394 (coe v0)
-- Once.LinCore.VCode.Machine._.argM
d_argM_624 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_Kind_352 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
d_argM_624 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_argM_624 v1
du_argM_624 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Kind_352 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
du_argM_624 v0 = coe du_argM_364 (coe v0)
-- Once.LinCore.VCode.Machine._.bufIn
d_bufIn_626 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
d_bufIn_626 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufIn_626 v1
du_bufIn_626 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_Mem_252 -> T_Mem_252
du_bufIn_626 v0 = coe du_bufIn_322 (coe v0)
-- Once.LinCore.VCode.Machine._.bufOut
d_bufOut_628 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_bufOut_628 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_bufOut_628 v1
du_bufOut_628 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_bufOut_628 v0 = coe du_bufOut_336 (coe v0)
-- Once.LinCore.VCode.Machine._.faultM
d_faultM_630 :: T_Mem_252 -> T_Mem_252
d_faultM_630 = coe d_faultM_264
-- Once.LinCore.VCode.Machine._.gets
d_gets_632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
d_gets_632 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_gets_632
du_gets_632 ::
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64]
du_gets_632 = coe du_gets_238
-- Once.LinCore.VCode.Machine._.kind
d_kind_640 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_352
d_kind_640 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_kind_640
du_kind_640 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> T_Kind_352
du_kind_640 v0 v1 = coe du_kind_362 v1
-- Once.LinCore.VCode.Machine._.named
d_named_644 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_named_644 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_named_644 v3
du_named_644 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  AgdaAny ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_named_644 v0 = coe du_named_300 (coe v0)
-- Once.LinCore.VCode.Machine._.nzRun
d_nzRun_646 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
d_nzRun_646 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_nzRun_646 v1
du_nzRun_646 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
du_nzRun_646 v0 = coe du_nzRun_432 (coe v0)
-- Once.LinCore.VCode.Machine._.opRun
d_opRun_648 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_opRun_648 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_opRun_648 v1
du_opRun_648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.T_Sig_680 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  Integer -> T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_opRun_648 v0 = coe du_opRun_414 (coe v0)
-- Once.LinCore.VCode.Machine._.outOf
d_outOf_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_outOf_650 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_outOf_650
du_outOf_650 ::
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_outOf_650 = coe du_outOf_296
-- Once.LinCore.VCode.Machine._.run
d_run_652 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  T_Mem_252 -> T_Mem_252
d_run_652 ~v0 v1 ~v2 ~v3 ~v4 ~v5 = du_run_652 v1
du_run_652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848 ->
  T_Mem_252 -> T_Mem_252
du_run_652 v0 = coe du_run_270 (coe v0)
-- Once.LinCore.VCode.Machine._.set
d_set_654 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_set_654 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_set_654 v3
du_set_654 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_set_654 v0 = coe du_set_208 (coe v0)
-- Once.LinCore.VCode.Machine._.sets
d_sets_656 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_sets_656 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_sets_656 v3
du_sets_656 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [AgdaAny] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_sets_656 v0 = coe du_sets_218 (coe v0)
-- Once.LinCore.VCode.Machine._.stepI
d_stepI_658 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_658 ~v0 v1 ~v2 v3 v4 ~v5 = du_stepI_658 v1 v3 v4
du_stepI_658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  T_VIns_24 ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  T_Mem_252 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_658 v0 v1 v2 = coe du_stepI_442 (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Machine._.use
d_use_660 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_252 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_252 -> AgdaAny) -> AgdaAny
d_use_660 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_use_660
du_use_660 ::
  () ->
  (AgdaAny ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  T_Mem_252 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny) ->
  (T_Mem_252 -> AgdaAny) -> AgdaAny
du_use_660 v0 v1 v2 v3 v4 v5 = coe du_use_310 v1 v2 v3 v4 v5
-- Once.LinCore.VCode.Machine._.withI
d_withI_662 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
d_withI_662 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withI_662
du_withI_662 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
du_withI_662 = coe du_withI_280
-- Once.LinCore.VCode.Machine._.withO
d_withO_664 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
d_withO_664 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 = du_withO_664
du_withO_664 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_Mem_252 -> T_Mem_252
du_withO_664 = coe du_withO_282
-- Once.LinCore.VCode.Machine._.Mem.alloc
d_alloc_676 ::
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_750
d_alloc_676 v0 = coe d_alloc_260 (coe v0)
-- Once.LinCore.VCode.Machine._.Mem.loc
d_loc_678 ::
  T_Mem_252 -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_554
d_loc_678 v0 = coe d_loc_258 (coe v0)
-- Once.LinCore.VCode.Machine.VProg
d_VProg_694 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) -> ()
d_VProg_694 = erased
-- Once.LinCore.VCode.Machine.findFn
d_findFn_696 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_158
d_findFn_696 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_findFn_696 v6 v7
du_findFn_696 ::
  [T_VFun_158] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 -> Maybe T_VFun_158
du_findFn_696 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Relation.Nullary.Decidable.Core.d_does_28
                (coe
                   MAlonzo.Code.Once.CCC.Label.d__'8799''7473'__94
                   (coe d_name_172 (coe v2)) (coe v1)))
             (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             (coe du_findFn_696 (coe v3) (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.blockAt
d_blockAt_706 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VBlock_142] -> Integer -> Maybe T_VBlock_142
d_blockAt_706 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_blockAt_706 v6 v7
du_blockAt_706 :: [T_VBlock_142] -> Integer -> Maybe T_VBlock_142
du_blockAt_706 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe du_blockAt_706 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp
d_Susp_720 a0 a1 a2 a3 a4 a5 = ()
data T_Susp_720
  = C_susp_742 Integer [T_VBlock_142]
               (AgdaAny ->
                Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
               T_VCode_118 [AgdaAny]
-- Once.LinCore.VCode.Machine.Susp.sframe
d_sframe_732 :: T_Susp_720 -> Integer
d_sframe_732 v0
  = case coe v0 of
      C_susp_742 v1 v2 v3 v4 v5 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.sblocks
d_sblocks_734 :: T_Susp_720 -> [T_VBlock_142]
d_sblocks_734 v0
  = case coe v0 of
      C_susp_742 v1 v2 v3 v4 v5 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.senv
d_senv_736 ::
  T_Susp_720 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_senv_736 v0
  = case coe v0 of
      C_susp_742 v1 v2 v3 v4 v5 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.scode
d_scode_738 :: T_Susp_720 -> T_VCode_118
d_scode_738 v0
  = case coe v0 of
      C_susp_742 v1 v2 v3 v4 v5 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.Susp.sres
d_sres_740 :: T_Susp_720 -> [AgdaAny]
d_sres_740 v0
  = case coe v0 of
      C_susp_742 v1 v2 v3 v4 v5 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState
d_VState_744 a0 a1 a2 a3 a4 a5 = ()
data T_VState_744
  = C_vstate_770 Integer [T_VBlock_142] T_VCode_118
                 (AgdaAny ->
                  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64)
                 T_Mem_252 [T_Susp_720]
-- Once.LinCore.VCode.Machine.VState.frame
d_frame_758 :: T_VState_744 -> Integer
d_frame_758 v0
  = case coe v0 of
      C_vstate_770 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.blocks
d_blocks_760 :: T_VState_744 -> [T_VBlock_142]
d_blocks_760 v0
  = case coe v0 of
      C_vstate_770 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.code
d_code_762 :: T_VState_744 -> T_VCode_118
d_code_762 v0
  = case coe v0 of
      C_vstate_770 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.env
d_env_764 ::
  T_VState_744 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_764 v0
  = case coe v0 of
      C_vstate_770 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.vmem
d_vmem_766 :: T_VState_744 -> T_Mem_252
d_vmem_766 v0
  = case coe v0 of
      C_vstate_770 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.VState.stack
d_stack_768 :: T_VState_744 -> [T_Susp_720]
d_stack_768 v0
  = case coe v0 of
      C_vstate_770 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.∅
d_'8709'_772 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_'8709'_772 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 = du_'8709'_772
du_'8709'_772 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_'8709'_772 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.LinCore.VCode.Machine.enterM
d_enterM_774 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) -> Integer -> T_Mem_252 -> T_Mem_252
d_enterM_774 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_enterM_774 v1 v6 v7
du_enterM_774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Mem_252 -> T_Mem_252
du_enterM_774 v0 v1 v2
  = case coe v2 of
      C_mem_262 v3 v4
        -> coe
             C_mem_262
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572 (coe v3))
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_clear'45'frame_990 (coe v0)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574 (coe v3))
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_116 v0
                      (coe
                         MAlonzo.Code.Once.CCC.FrameSemantics.d_shift'45'frame_116 v0
                         (MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_856
                            (coe v4))
                         (1 :: Integer))
                      v1)
                   (coe v1))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_578 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582 (coe v3))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_584 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Machine.Flat.d_grow'45'frame_1608 (coe v0)
                (coe v1)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_enter'45'call_1146 (coe v0)
                   (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.leaveM
d_leaveM_784 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) -> Integer -> T_Mem_252 -> T_Mem_252
d_leaveM_784 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 = du_leaveM_784 v6 v7
du_leaveM_784 :: Integer -> T_Mem_252 -> T_Mem_252
du_leaveM_784 v0 v1
  = case coe v1 of
      C_mem_262 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                eqInt (coe v0)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'slots_860
                   (coe v3)))
             (coe
                C_mem_262 (coe v2)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.du_leave'45'frame_1162
                   (coe v3)))
             (coe
                C_mem_262
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580 (coe v2))
                   (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582 (coe v2))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
                (coe v3))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.faultS
d_faultS_792 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) -> T_VState_744 -> T_VState_744
d_faultS_792 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_faultS_792 v6
du_faultS_792 :: T_VState_744 -> T_VState_744
du_faultS_792 v0
  = coe
      C_vstate_770 (coe d_frame_758 (coe v0)) (coe d_blocks_760 (coe v0))
      (coe d_code_762 (coe v0)) (coe d_env_764 (coe v0))
      (coe
         C_mem_262
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
               (coe d_loc_258 (coe d_vmem_766 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
               (coe d_loc_258 (coe d_vmem_766 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
               (coe d_loc_258 (coe d_vmem_766 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
               (coe d_loc_258 (coe d_vmem_766 (coe v0))))
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_582
               (coe d_loc_258 (coe d_vmem_766 (coe v0))))
            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
         (coe d_alloc_260 (coe d_vmem_766 (coe v0))))
      (coe d_stack_768 (coe v0))
-- Once.LinCore.VCode.Machine.callS
d_callS_796 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_VState_744 ->
  Maybe T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_118 -> [AgdaAny] -> T_VState_744
d_callS_796 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8 v9 v10
  = du_callS_796 v1 v3 v5 v6 v7 v8 v9 v10
du_callS_796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (T_VFun_158 -> Integer) ->
  T_VState_744 ->
  Maybe T_VFun_158 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VCode_118 -> [AgdaAny] -> T_VState_744
du_callS_796 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_vstate_770 (coe v2 v8) (coe d_blocks_180 (coe v8))
             (coe d_entry_178 (coe v8))
             (coe
                du_sets_218 (coe v1) (\ v9 -> coe du_'8709'_772)
                (coe d_params_176 (coe v8)) (coe v5))
             (coe du_enterM_774 (coe v0) (coe v2 v8) (coe d_vmem_766 (coe v3)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   C_susp_742 (coe d_frame_758 (coe v3)) (coe d_blocks_760 (coe v3))
                   (coe d_env_764 (coe v3)) (coe v6) (coe v7))
                (coe d_stack_768 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_faultS_792 (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.jumpS
d_jumpS_816 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_VState_744 -> Integer -> [AgdaAny] -> T_VState_744
d_jumpS_816 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_jumpS_816 v3 v6 v7 v8
du_jumpS_816 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_744 -> Integer -> [AgdaAny] -> T_VState_744
du_jumpS_816 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                C_vstate_770 (coe d_frame_758 (coe v1)) (coe d_blocks_760 (coe v1))
                (coe d_body_152 (coe v4))
                (coe
                   du_sets_218 (coe v0) (coe d_env_764 (coe v1))
                   (coe d_params_150 (coe v4)) (coe v5))
                (coe d_vmem_766 (coe v1)) (coe d_stack_768 (coe v1)))
           (coe du_faultS_792 (coe v1))
           (coe du_gets_238 (coe d_env_764 (coe v1)) (coe v3)))
      (coe du_faultS_792 (coe v1))
      (coe du_blockAt_706 (coe d_blocks_760 (coe v1)) (coe v2))
-- Once.LinCore.VCode.Machine.retS
d_retS_828 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_VState_744 ->
  [T_Susp_720] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_744
d_retS_828 ~v0 ~v1 ~v2 v3 ~v4 ~v5 v6 v7 v8
  = du_retS_828 v3 v6 v7 v8
du_retS_828 ::
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  T_VState_744 ->
  [T_Susp_720] ->
  Maybe [MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64] ->
  T_VState_744
du_retS_828 v0 v1 v2 v3
  = case coe v2 of
      [] -> coe du_faultS_792 (coe v1)
      (:) v4 v5
        -> case coe v4 of
             C_susp_742 v6 v7 v8 v9 v10
               -> case coe v3 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v11
                      -> coe
                           C_vstate_770 (coe v6) (coe v7) (coe v9)
                           (coe du_sets_218 (coe v0) (coe v8) (coe v10) (coe v11))
                           (coe
                              du_leaveM_784 (coe d_frame_758 (coe v1)) (coe d_vmem_766 (coe v1)))
                           (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe du_faultS_792 (coe v1)
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.codeEntry
d_codeEntry_864 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_Mem_252 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeEntry_864 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 = du_codeEntry_864 v6
du_codeEntry_864 ::
  T_Mem_252 -> Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeEntry_864 v0 = coe du_codeOf_872 (coe du_outOf_296 (coe v0))
-- Once.LinCore.VCode.Machine._.codeOf
d_codeOf_872 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  T_Mem_252 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_codeOf_872 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_codeOf_872 v7
du_codeOf_872 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Label.T_EntryId_22
du_codeOf_872 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v2
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
         _ -> coe v1)
-- Once.LinCore.VCode.Machine.stepS
d_stepS_876 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] -> T_VState_744 -> T_VState_744
d_stepS_876 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_stepS_876 v1 v3 v4 v5 v6 v7
du_stepS_876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] -> T_VState_744 -> T_VState_744
du_stepS_876 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_578
         (coe d_loc_258 (coe d_vmem_766 (coe v5))))
      (coe v5)
      (coe
         du_go_890 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
         (coe d_code_762 (coe v5)))
-- Once.LinCore.VCode.Machine._.e
d_e_886 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] ->
  T_VState_744 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_e_886 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_e_886 v7
du_e_886 ::
  T_VState_744 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_e_886 v0 = coe d_env_764 (coe v0)
-- Once.LinCore.VCode.Machine._.m
d_m_888 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] -> T_VState_744 -> T_Mem_252
d_m_888 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 = du_m_888 v7
du_m_888 :: T_VState_744 -> T_Mem_252
du_m_888 v0 = coe d_vmem_766 (coe v0)
-- Once.LinCore.VCode.Machine._.go
d_go_890 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] -> T_VState_744 -> T_VCode_118 -> T_VState_744
d_go_890 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_go_890 v1 v3 v4 v5 v6 v7 v8
du_go_890 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] -> T_VState_744 -> T_VCode_118 -> T_VState_744
du_go_890 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      C__'10814'__122 v7 v8
        -> let v9
                 = coe
                     C_vstate_770 (coe d_frame_758 (coe v5)) (coe d_blocks_760 (coe v5))
                     (coe v8)
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                        (coe
                           du_stepI_442 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_886 (coe v5)) (coe du_m_888 (coe v5))))
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                        (coe
                           du_stepI_442 (coe v0) (coe v1) (coe v2) (coe v7)
                           (coe du_e_886 (coe v5)) (coe du_m_888 (coe v5))))
                     (coe d_stack_768 (coe v5)) in
           coe
             (case coe v7 of
                C_vcall_104 v10 v11 v12
                  -> coe
                       MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                       (\ v13 ->
                          coe
                            du_callS_796 (coe v0) (coe v1) (coe v3) (coe v5)
                            (coe
                               du_findFn_696 (coe v4)
                               (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v10)))
                            (coe v13) (coe v8) (coe v12))
                       (coe du_faultS_792 (coe v5))
                       (coe du_gets_238 (coe du_e_886 (coe v5)) (coe v11))
                C_vcallc_114 v10 v11 v12 v13
                  -> coe
                       du_use_310 (coe du_e_886 (coe v5)) (coe v10)
                       (coe du_m_888 (coe v5))
                       (coe
                          (\ v14 ->
                             coe
                               MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                               (\ v15 ->
                                  coe
                                    MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                                    (\ v16 ->
                                       coe
                                         du_callS_796 (coe v0) (coe v1) (coe v3)
                                         (coe
                                            C_vstate_770 (coe d_frame_758 (coe v5))
                                            (coe d_blocks_760 (coe v5)) (coe d_code_762 (coe v5))
                                            (coe d_env_764 (coe v5))
                                            (coe
                                               du_run_270 (coe v0)
                                               (coe
                                                  MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2832
                                                     (coe
                                                        MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2824
                                                        (coe
                                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                        (coe v11)))
                                                  (coe
                                                     MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                               (coe du_withI_280 (coe v14) (coe du_m_888 (coe v5))))
                                            (coe d_stack_768 (coe v5)))
                                         (coe du_findFn_696 (coe v4) (coe v16)) (coe v15) (coe v8)
                                         (coe v13))
                                    (coe du_faultS_792 (coe v5))
                                    (coe
                                       du_codeEntry_864
                                       (coe
                                          du_run_270 (coe v0)
                                          (coe
                                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_2850
                                             (coe
                                                MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_2832
                                                (coe
                                                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_2824
                                                   (coe
                                                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
                                                   (coe v11)))
                                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
                                          (coe du_withI_280 (coe v14) (coe du_m_888 (coe v5))))))
                               (coe du_faultS_792 (coe v5))
                               (coe du_gets_238 (coe du_e_886 (coe v5)) (coe v12))))
                       (coe
                          (\ v14 ->
                             coe
                               C_vstate_770 (coe d_frame_758 (coe v5)) (coe d_blocks_760 (coe v5))
                               (coe d_code_762 (coe v5)) (coe d_env_764 (coe v5)) (coe v14)
                               (coe d_stack_768 (coe v5))))
                _ -> coe v9)
      C_jmp_126 v7 v8
        -> coe du_jumpS_816 (coe v1) (coe v5) (coe v7) (coe v8)
      C_brt_134 v7 v8 v9 v10 v11
        -> coe
             du_use_310 (coe du_e_886 (coe v5)) (coe v7) (coe du_m_888 (coe v5))
             (coe
                (\ v12 ->
                   coe
                     MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
                     (\ v13 ->
                        coe
                          MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v13)
                          (coe du_jumpS_816 (coe v1) (coe v5) (coe v8) (coe v9))
                          (coe du_jumpS_816 (coe v1) (coe v5) (coe v10) (coe v11)))
                     (coe du_faultS_792 (coe v5))
                     (coe
                        MAlonzo.Code.Once.CCC.Machine.Flat.du_tag'45'test_128
                        (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v12)))))
             (coe
                (\ v12 ->
                   coe
                     C_vstate_770 (coe d_frame_758 (coe v5)) (coe d_blocks_760 (coe v5))
                     (coe d_code_762 (coe v5)) (coe d_env_764 (coe v5)) (coe v12)
                     (coe d_stack_768 (coe v5))))
      C_ret_136 v7
        -> coe
             du_retS_828 (coe v1) (coe v5) (coe d_stack_768 (coe v5))
             (coe du_gets_238 (coe du_e_886 (coe v5)) (coe v7))
      C_leave_138
        -> coe
             C_vstate_770 (coe d_frame_758 (coe v5)) (coe d_blocks_760 (coe v5))
             (coe d_code_762 (coe v5)) (coe d_env_764 (coe v5))
             (coe
                C_mem_262
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_586
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_572
                      (coe d_loc_258 (coe du_m_888 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_574
                      (coe d_loc_258 (coe du_m_888 (coe v5))))
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_576
                      (coe d_loc_258 (coe du_m_888 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_580
                      (coe d_loc_258 (coe du_m_888 (coe v5))))
                   (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_584
                      (coe d_loc_258 (coe du_m_888 (coe v5)))))
                (coe d_alloc_260 (coe du_m_888 (coe v5))))
             (coe d_stack_768 (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Machine.stepsS
d_stepsS_950 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] -> Integer -> T_VState_744 -> T_VState_744
d_stepsS_950 ~v0 v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_stepsS_950 v1 v3 v4 v5 v6 v7 v8
du_stepsS_950 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Flat.T_Base_46 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_2848) ->
  (T_VFun_158 -> Integer) ->
  [T_VFun_158] -> Integer -> T_VState_744 -> T_VState_744
du_stepsS_950 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      0 -> coe v6
      _ -> let v7 = subInt (coe v5) (coe (1 :: Integer)) in
           coe
             (coe
                du_stepsS_950 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v7)
                (coe
                   du_stepS_876 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                   (coe v6)))
