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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Arith.Machine.TwoAddr
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.RegSigop.imm32-bound
d_imm32'45'bound_10 :: Integer
d_imm32'45'bound_10 = coe (2147483648 :: Integer)
-- Once.CCC.Target.X86-64.RegSigop.eqR
d_eqR_12 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_eqR_12 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
-- Once.CCC.Target.X86-64.RegSigop.regOf
d_regOf_18 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  Maybe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
d_regOf_18 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.readsM
d_readsM_22 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Mem_10 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_readsM_22 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base_12 v3
           -> coe d_eqR_12 (coe v3) (coe v1)
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14 v3 v4
           -> coe d_eqR_12 (coe v3) (coe v1)
         _ -> coe v2)
-- Once.CCC.Target.X86-64.RegSigop.readsO
d_readsO_36 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_readsO_36 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v2
        -> coe d_eqR_12 (coe v2) (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40 v2
        -> coe d_readsM_22 (coe v2) (coe v1)
      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 v2
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.arch
d_arch_48 ::
  MAlonzo.Code.Once.Arith.Machine.TwoAddr.T_TwoAddrArch_8
d_arch_48
  = coe
      MAlonzo.Code.Once.Arith.Machine.TwoAddr.C_constructor_70 d_eqR_12
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42)
      d_regOf_18 d_readsO_36
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imul_56)
      (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ud2_84)
      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r8_26)
      d_imm32'45'bound_10
-- Once.CCC.Target.X86-64.RegSigop.reg-ops
d_reg'45'ops_50 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_796
d_reg'45'ops_50
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_constructor_826
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_inline'63'_280
           (coe d_arch_48) v2)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
      (coe MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe (2 :: Integer)))
      (coe
         MAlonzo.Code.Once.Target.GpOrder.du_sclob_94
         (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_gp'45'order_50))
-- Once.CCC.Target.X86-64.RegSigop.rsigop-x86
d_rsigop'45'x86_56 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_rsigop'45'x86_56 ~v0 ~v1 v2 v3 v4 = du_rsigop'45'x86_56 v2 v3 v4
du_rsigop'45'x86_56 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
du_rsigop'45'x86_56 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.TwoAddr.du_rsigop_300
      (coe d_arch_48) (coe v0) (coe v1) (coe v2)
