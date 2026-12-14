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

module MAlonzo.Code.Once.CCC.Target.RiscV64.RegSigop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Data.Integer.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Arith.Machine.ThreeAddr
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.RiscV64.PhysReg

-- Once.CCC.Target.RiscV64.RegSigop.imm12-bound
d_imm12'45'bound_10 :: Integer
d_imm12'45'bound_10 = coe (2048 :: Integer)
-- Once.CCC.Target.RiscV64.RegSigop.eqR
d_eqR_12 ::
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 -> Bool
d_eqR_12 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_showReg_52 (coe v1))
-- Once.CCC.Target.RiscV64.RegSigop.arch
d_arch_18 ::
  MAlonzo.Code.Once.Arith.Machine.ThreeAddr.T_ThreeAddrArch_8
d_arch_18
  = coe
      MAlonzo.Code.Once.Arith.Machine.ThreeAddr.C_constructor_74 d_eqR_12
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_add_16)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_sub_18)
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_28 (coe v0)
           (coe v1) (coe v2))
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_addi_28 (coe v0)
           (coe v1) (coe MAlonzo.Code.Data.Integer.Base.d_'45'__260 (coe v2)))
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mul_20)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_divr_22)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_remr_24)
      (\ v0 v1 ->
         coe
           MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_li_30 (coe v0)
           (coe v1))
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_mv_38)
      (coe MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.C_unimp_70)
      (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t2_46)
      (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.C_t3_48)
      d_imm12'45'bound_10
-- Once.CCC.Target.RiscV64.RegSigop.reg-ops
d_reg'45'ops_36 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_RegOps_796
d_reg'45'ops_36
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_constructor_838
      (\ v0 v1 v2 ->
         coe
           MAlonzo.Code.Once.Arith.Machine.ThreeAddr.du_inline'63'_338
           (coe d_arch_18) v2)
      (coe
         (\ v0 v1 v2 v3 ->
            coe
              MAlonzo.Code.Once.Arith.Machine.ThreeAddr.du_inline'63'_338
              (coe d_arch_18) (coe v2)))
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      (coe MAlonzo.Code.Data.Nat.Base.d_pred_196 (coe (2 :: Integer)))
      (coe
         MAlonzo.Code.Once.Target.GpOrder.du_sclob_94
         (coe MAlonzo.Code.Once.Target.RiscV64.PhysReg.d_gp'45'order_60))
-- Once.CCC.Target.RiscV64.RegSigop.rsigop-riscv
d_rsigop'45'riscv_46 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
d_rsigop'45'riscv_46 ~v0 ~v1 v2 v3 v4
  = du_rsigop'45'riscv_46 v2 v3 v4
du_rsigop'45'riscv_46 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.RiscV64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.RiscV64.Syntax.T_Instr_10]
du_rsigop'45'riscv_46 v0 v1 v2
  = coe
      MAlonzo.Code.Once.Arith.Machine.ThreeAddr.du_rsigop_358
      (coe d_arch_18) (coe v0) (coe v1) (coe v2)
