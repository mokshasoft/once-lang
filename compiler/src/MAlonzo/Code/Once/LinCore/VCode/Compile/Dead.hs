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
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Order
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify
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
d_body_208 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_body_208 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VBlock.params
d_params_210 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152 -> [AgdaAny]
d_params_210 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.blocks
d_blocks_226 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_152]
d_blocks_226 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.entry
d_entry_228 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128
d_entry_228 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.frame
d_frame_230 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_frame_230 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.name
d_name_232 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_232 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.params
d_params_234 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> [AgdaAny]
d_params_234 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0)
-- Once.LinCore.VCode.Compile.Dead._.VFun.retw
d_retw_236 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 -> Integer
d_retw_236 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0)
-- Once.LinCore.VCode.Compile.Dead.pure?
d_pure'63'_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
d_pure'63'_286 ~v0 v1 = du_pure'63'_286 v1
du_pure'63'_286 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 -> Bool
du_pure'63'_286 v0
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
         _ -> coe v1)
-- Once.LinCore.VCode.Compile.Dead.Walk.jlive
d_jlive_328 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
d_jlive_328 ~v0 v1 v2 v3 v4 = du_jlive_328 v1 v2 v3 v4
du_jlive_328 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) -> Integer -> [Integer] -> [Integer]
du_jlive_328 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_274
      (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_284
         (coe v0 v2) (coe v1 v2))
-- Once.LinCore.VCode.Compile.Dead.Walk.stepI
d_stepI_334 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_stepI_334 ~v0 ~v1 ~v2 v3 v4 = du_stepI_334 v3 v4
du_stepI_334 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VIns_26 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_stepI_334 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                (coe du_pure'63'_286 (coe v0))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      MAlonzo.Code.Data.Bool.ListAction.du_any_14
                      (coe
                         (\ v4 ->
                            coe
                              MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_memN_268 v4 v3))
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_294
                         (coe v0)))))
             (coe v1)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 (coe v0)
                   (coe v2))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_274
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_useI_292 (coe v0))
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_minusN_284
                      (coe v3)
                      (coe
                         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_defI_294
                         (coe v0)))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Dead.Walk.dc
d_dc_344 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_dc_344 ~v0 v1 v2 v3 = du_dc_344 v1 v2 v3
du_dc_344 ::
  (Integer -> [Integer]) ->
  (Integer -> [Integer]) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_128 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_dc_344 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C__'10814'__132 v3 v4
        -> coe
             du_stepI_334 (coe v3) (coe du_dc_344 (coe v0) (coe v1) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_jmp_136 v3 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe du_jlive_328 (coe v0) (coe v1) (coe v3) (coe v4))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_brt_144 v3 v4 v5 v6 v7
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe
                MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_274
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v3)
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_unionN_274
                   (coe du_jlive_328 (coe v0) (coe v1) (coe v4) (coe v5))
                   (coe du_jlive_328 (coe v0) (coe v1) (coe v6) (coe v7))))
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_ret_146 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_leave_148
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Compile.Dead.deadAt
d_deadAt_366 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [[Integer]] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_deadAt_366 ~v0 v1 v2 = du_deadAt_366 v1 v2
du_deadAt_366 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  [[Integer]] -> MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
du_deadAt_366 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vfun_196
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_184 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_186 (coe v0))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_188 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
         (coe
            du_dc_344
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_580
               (coe v1))
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_594
               (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
            (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_190 (coe v0))))
      (coe
         MAlonzo.Code.Data.List.Base.du_map_22
         (coe
            (\ v2 ->
               coe
                 MAlonzo.Code.Once.LinCore.VCode.Syntax.C_vblock_164
                 (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_160 (coe v2))
                 (coe
                    MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                    (coe
                       du_dc_344
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_lookupL_580
                          (coe v1))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.du_paramsOf_594
                          (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
                       (coe
                          MAlonzo.Code.Once.LinCore.VCode.Syntax.d_body_162 (coe v2))))))
         (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_192 (coe v0)))
      (coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_194 (coe v0))
-- Once.LinCore.VCode.Compile.Dead.deadOnce
d_deadOnce_374 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_deadOnce_374 v0 v1
  = coe
      du_deadAt_366 (coe v1)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Compile.Alloc.d_livesF_790 (coe v0)
         (coe v1))
-- Once.LinCore.VCode.Compile.Dead.deadF
d_deadF_378 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_deadF_378 v0 v1
  = coe
      d_deadOnce_374 (coe v0)
      (coe
         d_deadOnce_374 (coe v0) (coe d_deadOnce_374 (coe v0) (coe v1)))
-- Once.LinCore.VCode.Compile.Dead.deadC
d_deadC_382 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_168
d_deadC_382 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Order.du_orderF_376
      (coe
         d_deadF_378 (coe v0)
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Compile.ChainFree.du_chainF_902
            (coe
               MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_coalF_1774
               (coe v0)
               (coe
                  MAlonzo.Code.Once.LinCore.VCode.Compile.Simplify.d_reuseF_2050
                  (coe v0) (coe v1)))))
