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

module MAlonzo.Code.Once.LinCore.VCode.Compile.Dead where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Bool.ListAction
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.ChainFree
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.KnownBr
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Order
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.PeelCall
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.SameStore
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.TailCall
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics

-- Once.LinCore.VCode.Compile.Dead._.VBlock
d_VBlock_16 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VCode
d_VCode_20 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VFun
d_VFun_22 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VIns
d_VIns_26 a0 a1 = ()
-- Once.LinCore.VCode.Compile.Dead._.VBlock.body
d_body_212 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_body_212 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VBlock.params
d_params_214 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158 -> [AgdaAny]
d_params_214 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.blocks
d_blocks_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_158]
d_blocks_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.entry
d_entry_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134
d_entry_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.frame
d_frame_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_frame_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.name
d_name_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.params
d_params_238 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> [AgdaAny]
d_params_238 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.retw
d_retw_240 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 -> Integer
d_retw_240 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0)
-- Once.LinCore.VCode.Compile.Dead.pure?
d_pure'63'_292 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pure'63'_292 ~v0 v1 = du_pure'63'_292 v1
du_pure'63'_292 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pure'63'_292 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vmov_34 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vld_42 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vaddr_58 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vlit_76 v2 v3 v4
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vtag_82 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vcode_86 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vnz_100 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vz_106 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Dead.Walk.jlive
d_jlive_338 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_338 ~v0 v1 v2 v3 v4 = du_jlive_338 v1 v2 v3 v4
du_jlive_338 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_338 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_280
      (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_290
         (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Dead.Walk.stepI
d_stepI_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_344 ~v0 ~v1 ~v2 v3 v4 = du_stepI_344 v3 v4
du_stepI_344 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_344 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pure'63'_292 (coe v0))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      MAlonzo.Code.Data.Bool.ListAction.du_any_14
                      (coe
                         (\ v4 ->
                            coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_274 v4 v3))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_300
                         (coe v0)))))
             (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 (coe v0)
                   (coe v2))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_280
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_298 (coe v0))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_290
                      (coe v3)
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_300
                         (coe v0)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Dead.Walk.dc
d_dc_354 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dc_354 ~v0 v1 v2 v3 = du_dc_354 v1 v2 v3
du_dc_354 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_134 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dc_354 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__138 v3 v4
        -> coe
             du_stepI_344 (coe v3) (coe du_dc_354 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_142 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe du_jlive_338 (coe v0) (coe v1) (coe v3) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_150 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_280
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_280
                   (coe du_jlive_338 (coe v0) (coe v1) (coe v4) (coe v5))
                   (coe du_jlive_338 (coe v0) (coe v1) (coe v6) (coe v7))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_152 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_154
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Dead.deadAt
d_deadAt_376 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [[Integer]] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_deadAt_376 ~v0 v1 v2 = du_deadAt_376 v1 v2
du_deadAt_376 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  [[Integer]] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
du_deadAt_376 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_202
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_190 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_192 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_194 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_dc_354
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_594
               (coe v1))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_608
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_196 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_170
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_166 (coe v2))
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       du_dc_354
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_594
                          (coe v1))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_608
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_168 (coe v2))))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_198 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_200 (coe v0))
-- Once.LinCore.VCode.Compile.Dead.deadOnce
d_deadOnce_384 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_deadOnce_384 v0 v1
  = coe
      du_deadAt_376 (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_804 (coe v0)
         (coe v1))
-- Once.LinCore.VCode.Compile.Dead.deadF
d_deadF_388 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_deadF_388 v0 v1
  = coe
      d_deadOnce_384 (coe v0)
      (coe
         d_deadOnce_384 (coe v0) (coe d_deadOnce_384 (coe v0) (coe v1)))
-- Once.LinCore.VCode.Compile.Dead.deadA
d_deadA_392 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_deadA_392 v0 v1
  = coe
      d_deadF_388 (coe v0)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.SameStore.du_sameF_430
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.ChainFree.du_chainF_908
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_coalF_1794
               (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_reuseF_2070
                  (coe v0)
                  (coe
                     MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.du_zfuseF_2122
                     (coe v1))))))
-- Once.LinCore.VCode.Compile.Dead.deadB
d_deadB_396 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174] ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_deadB_396 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Order.du_orderF_382
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.TailCall.d_tailF_502
         (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.KnownBr.du_knownF_458
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.PeelCall.d_peelF_888
               (coe v0) (coe v1) (coe v2))))
-- Once.LinCore.VCode.Compile.Dead.deadC
d_deadC_402 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_174
d_deadC_402 v0 v1
  = coe
      d_deadB_396 (coe v0)
      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      (coe d_deadA_392 (coe v0) (coe v1))
